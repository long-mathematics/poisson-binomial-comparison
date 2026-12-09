#!/usr/bin/env python3
"""Validate the Bernoulli overlap certificates using exact rational arithmetic.

Run with Python 3.10 or later; only the standard library is required.
The certificate calculations use polynomial products and sorted odds.  Cube
enumeration is confined to independent validation routines.  A refined
certificate enumerates assignments of the explicitly revealed coordinates,
while the unrevealed coordinates are always handled by polynomial products.
The finite checks do not establish either unrestricted conjecture.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
from time import perf_counter
from typing import Iterable, Sequence


Rational = Fraction | int
ZERO = Fraction(0)
ONE = Fraction(1)


def _fraction(value: Rational) -> Fraction:
    """Accept exact rational inputs, rejecting accidental floating-point data."""
    if not isinstance(value, (Fraction, int)):
        raise TypeError("Use Fraction or int inputs, not floating-point values.")
    return Fraction(value)


def _probabilities(values: Sequence[Rational]) -> tuple[Fraction, ...]:
    result = tuple(_fraction(value) for value in values)
    if any(not ZERO < value < ONE for value in result):
        raise ValueError("All Bernoulli probabilities must lie strictly between 0 and 1.")
    return result


def _pair(
    p: Sequence[Rational], q: Sequence[Rational]
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    p_values, q_values = _probabilities(p), _probabilities(q)
    if len(p_values) != len(q_values):
        raise ValueError("The two parameter vectors must have the same length.")
    return p_values, q_values


def linear_product(
    factors: Iterable[tuple[Rational, Rational]],
) -> tuple[Fraction, ...]:
    """Return coefficients of the product of factors a + b*z, in degree order."""
    coefficients = [ONE]
    for constant, linear in factors:
        constant, linear = _fraction(constant), _fraction(linear)
        updated = [ZERO] * (len(coefficients) + 1)
        for degree, coefficient in enumerate(coefficients):
            updated[degree] += constant * coefficient
            updated[degree + 1] += linear * coefficient
        coefficients = updated
    return tuple(coefficients)


def _prefix_products(values: Iterable[Fraction]) -> tuple[Fraction, ...]:
    products = [ONE]
    for value in values:
        products.append(products[-1] * value)
    return tuple(products)


@dataclass(frozen=True)
class LikelihoodCell:
    """The exact input quantities and certified reserve for one partition cell."""

    count: int
    fixed_bits: tuple[tuple[int, int], ...]
    p_mass: Fraction
    q_mass: Fraction
    second_moment_mass: Fraction
    likelihood_min: Fraction
    likelihood_max: Fraction
    reserve: Fraction

    @property
    def coarse_tv(self) -> Fraction:
        return abs(self.p_mass - self.q_mass) / 2

    @property
    def lower_bound(self) -> Fraction:
        return self.coarse_tv + self.reserve


@dataclass(frozen=True)
class LikelihoodCertificate:
    """A lower bound on TV, with its coarse-statistic and reserve contributions."""

    coarse_tv: Fraction
    reserve: Fraction
    cells: tuple[LikelihoodCell, ...]

    @property
    def lower_bound(self) -> Fraction:
        return self.coarse_tv + self.reserve


def _weighted_count_cells(
    p: tuple[Fraction, ...],
    q: tuple[Fraction, ...],
    p_weight: Fraction = ONE,
    q_weight: Fraction = ONE,
    fixed_bits: tuple[tuple[int, int], ...] = (),
) -> tuple[LikelihoodCell, ...]:
    """Compute count cells for two product laws with positive prior weights."""
    p_coefficients = linear_product((1 - value, value) for value in p)
    q_coefficients = linear_product((1 - value, value) for value in q)
    moment_coefficients = linear_product(
        ((1 - pi) ** 2 / (1 - qi), pi**2 / qi) for pi, qi in zip(p, q)
    )

    base_ratio = p_weight / q_weight
    odds_ratios = []
    for pi, qi in zip(p, q):
        base_ratio *= (1 - pi) / (1 - qi)
        odds_ratios.append(pi * (1 - qi) / (qi * (1 - pi)))
    odds_ratios.sort()
    lower_products = _prefix_products(odds_ratios)
    upper_products = _prefix_products(reversed(odds_ratios))
    count_offset = sum(bit for _, bit in fixed_bits)

    cells = []
    for degree in range(len(p) + 1):
        p_mass = p_weight * p_coefficients[degree]
        q_mass = q_weight * q_coefficients[degree]
        second_moment_mass = (
            p_weight**2 / q_weight * moment_coefficients[degree]
        )
        lower = base_ratio * lower_products[degree]
        upper = base_ratio * upper_products[degree]
        reserve = ZERO
        if lower < ONE < upper:
            endpoint = upper if p_mass >= q_mass else lower
            numerator = (
                second_moment_mass - (1 + endpoint) * p_mass + endpoint * q_mass
            )
            reserve = max(ZERO, numerator) / (upper - lower)
        cells.append(
            LikelihoodCell(
                count=degree + count_offset,
                fixed_bits=fixed_bits,
                p_mass=p_mass,
                q_mass=q_mass,
                second_moment_mass=second_moment_mass,
                likelihood_min=lower,
                likelihood_max=upper,
                reserve=reserve,
            )
        )
    return tuple(cells)


def _aggregate(cells: Iterable[LikelihoodCell]) -> LikelihoodCertificate:
    cells = tuple(cells)
    return LikelihoodCertificate(
        coarse_tv=sum((cell.coarse_tv for cell in cells), ZERO),
        reserve=sum((cell.reserve for cell in cells), ZERO),
        cells=cells,
    )


def rational_certificate(
    p: Sequence[Rational], q: Sequence[Rational]
) -> LikelihoodCertificate:
    """Bound product TV using three polynomial products and sorted odds.

    Parameters must be interior probabilities.  The result's ``coarse_tv``
    is the TV of the count laws; ``lower_bound`` adds the certified reserve.
    """
    p_values, q_values = _pair(p, q)
    return _aggregate(_weighted_count_cells(p_values, q_values))


def refined_certificate(
    p: Sequence[Rational], q: Sequence[Rational], revealed: Iterable[int]
) -> LikelihoodCertificate:
    """Use the partition recording total count and the selected coordinate bits.

    The running time is O(2**r * ((n-r)**2 + r)), apart from rational
    arithmetic, where r is the number of revealed coordinates.  Refining
    this partition cannot decrease the certificate.
    """
    p_values, q_values = _pair(p, q)
    revealed = tuple(revealed)
    if any(not isinstance(index, int) for index in revealed):
        raise TypeError("Revealed coordinate indices must be integers.")
    if len(set(revealed)) != len(revealed):
        raise ValueError("A coordinate cannot be revealed more than once.")
    revealed = tuple(sorted(revealed))
    if any(index < 0 or index >= len(p_values) for index in revealed):
        raise ValueError("A revealed coordinate index is out of range.")
    revealed_set = set(revealed)
    remaining = tuple(index for index in range(len(p_values)) if index not in revealed_set)
    p_remaining = tuple(p_values[index] for index in remaining)
    q_remaining = tuple(q_values[index] for index in remaining)

    cells = []
    for bits in product((0, 1), repeat=len(revealed)):
        p_weight = q_weight = ONE
        fixed_bits = tuple(zip(revealed, bits))
        for index, bit in fixed_bits:
            p_weight *= p_values[index] if bit else 1 - p_values[index]
            q_weight *= q_values[index] if bit else 1 - q_values[index]
        cells.extend(
            _weighted_count_cells(
                p_remaining, q_remaining, p_weight, q_weight, fixed_bits
            )
        )
    return _aggregate(cells)


@dataclass(frozen=True)
class ScoreLayer:
    """Conditional score moments for the infinitesimal certificate."""

    count: int
    mass: Fraction
    mean: Fraction
    second_moment: Fraction
    variance: Fraction
    lower: Fraction
    upper: Fraction
    moment_surplus: Fraction
    reserve: Fraction


@dataclass(frozen=True)
class InfinitesimalCertificate:
    """TV derivative lower bounds for P_(p+epsilon*v) versus P_p."""

    count_derivative: Fraction
    reserve: Fraction
    homogeneous_derivative: Fraction
    layers: tuple[ScoreLayer, ...]

    @property
    def lower_bound(self) -> Fraction:
        return self.count_derivative + self.reserve


def infinitesimal_certificate(
    p: Sequence[Rational], direction: Sequence[Rational]
) -> InfinitesimalCertificate:
    """Compute conditional score moments by polynomial recursion, without a cube."""
    p_values = _probabilities(p)
    direction = tuple(_fraction(value) for value in direction)
    if len(p_values) != len(direction):
        raise ValueError("The baseline and direction must have the same length.")
    if any(value < 0 for value in direction):
        raise ValueError("This comparison uses a nonnegative parameter direction.")

    # Coefficients of E[z**S], E[Z*z**S], and E[Z**2*z**S].
    masses, first_moments, second_moments = [ONE], [ZERO], [ZERO]
    for pi, vi in zip(p_values, direction):
        updated_mass = [ZERO] * (len(masses) + 1)
        updated_first = [ZERO] * (len(masses) + 1)
        updated_second = [ZERO] * (len(masses) + 1)
        for bit, probability, score in (
            (0, 1 - pi, -vi / (1 - pi)),
            (1, pi, vi / pi),
        ):
            for degree, mass in enumerate(masses):
                target = degree + bit
                updated_mass[target] += probability * mass
                updated_first[target] += probability * (
                    first_moments[degree] + score * mass
                )
                updated_second[target] += probability * (
                    second_moments[degree]
                    + 2 * score * first_moments[degree]
                    + score**2 * mass
                )
        masses, first_moments, second_moments = (
            updated_mass,
            updated_first,
            updated_second,
        )

    slopes = sorted(vi / (pi * (1 - pi)) for pi, vi in zip(p_values, direction))
    constant = -sum((vi / (1 - pi) for pi, vi in zip(p_values, direction)), ZERO)
    lower_sums, upper_sums = [ZERO], [ZERO]
    for lower_slope, upper_slope in zip(slopes, reversed(slopes)):
        lower_sums.append(lower_sums[-1] + lower_slope)
        upper_sums.append(upper_sums[-1] + upper_slope)

    layers = []
    for count, mass in enumerate(masses):
        mean = first_moments[count] / mass
        second = second_moments[count] / mass
        lower, upper = constant + lower_sums[count], constant + upper_sums[count]
        endpoint = upper if mean >= 0 else lower
        surplus = second - endpoint * mean
        reserve = (
            mass * max(ZERO, surplus) / (upper - lower) if upper > lower else ZERO
        )
        layers.append(
            ScoreLayer(
                count=count,
                mass=mass,
                mean=mean,
                second_moment=second,
                variance=second - mean**2,
                lower=lower,
                upper=upper,
                moment_surplus=surplus,
                reserve=reserve,
            )
        )

    n = len(p_values)
    homogeneous_derivative = ZERO
    if n:
        average = sum(p_values, ZERO) / n
        threshold = int(n * average)
        homogeneous_derivative = (
            sum(direction, ZERO)
            * comb(n - 1, threshold)
            * average**threshold
            * (1 - average) ** (n - 1 - threshold)
        )
    return InfinitesimalCertificate(
        count_derivative=sum((abs(value) for value in first_moments), ZERO) / 2,
        reserve=sum((layer.reserve for layer in layers), ZERO),
        homogeneous_derivative=homogeneous_derivative,
        layers=tuple(layers),
    )


# The following cube routines are independent references used only by checks.
@lru_cache(maxsize=512)
def _cube_probabilities(p: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    probabilities = []
    for bits in product((0, 1), repeat=len(p)):
        probability = ONE
        for bit, pi in zip(bits, p):
            probability *= pi if bit else 1 - pi
        probabilities.append(probability)
    return tuple(probabilities)


def _enumerated_tv(p: Sequence[Rational], q: Sequence[Rational]) -> Fraction:
    p_values, q_values = _pair(p, q)
    return sum(
        (abs(a - b) for a, b in zip(_cube_probabilities(p_values), _cube_probabilities(q_values))),
        ZERO,
    ) / 2


def _enumerated_partition_tv(
    p: Sequence[Rational], q: Sequence[Rational], revealed: Iterable[int]
) -> Fraction:
    p_values, q_values = _pair(p, q)
    revealed = tuple(sorted(revealed))
    differences: dict[tuple[int, ...], Fraction] = {}
    for bits, p_mass, q_mass in zip(
        product((0, 1), repeat=len(p_values)),
        _cube_probabilities(p_values),
        _cube_probabilities(q_values),
    ):
        key = (sum(bits),) + tuple(bits[index] for index in revealed)
        differences[key] = differences.get(key, ZERO) + p_mass - q_mass
    return sum((abs(value) for value in differences.values()), ZERO) / 2


def _enumerated_score_derivative(
    p: Sequence[Rational], direction: Sequence[Rational]
) -> Fraction:
    p_values = _probabilities(p)
    direction = tuple(_fraction(value) for value in direction)
    total = ZERO
    for bits, probability in zip(
        product((0, 1), repeat=len(p_values)), _cube_probabilities(p_values)
    ):
        score = sum(
            (vi * (bit - pi) / (pi * (1 - pi)) for bit, pi, vi in zip(bits, p_values, direction)),
            ZERO,
        )
        total += probability * abs(score)
    return total / 2


def check_singleton_exactness() -> int:
    """Repeat the 1,536 exact singleton-plus-homogeneous comparisons."""
    grid = tuple(Fraction(numerator, 5) for numerator in range(1, 5))
    checked = 0
    for n in range(2, 8):
        for p0, q0, p1, q1 in product(grid, repeat=4):
            p = (p0,) + (p1,) * (n - 1)
            q = (q0,) + (q1,) * (n - 1)
            certificate = rational_certificate(p, q)
            exact = _enumerated_tv(p, q)
            assert certificate.lower_bound == exact, (p, q, certificate, exact)
            checked += 1
    assert checked == 1536
    return checked


def check_general_pairs_and_refinement() -> tuple[int, int]:
    """Check 729 general pairs and exactness after revealing one of three bits."""
    p_grid = (Fraction(1, 5), Fraction(2, 5), Fraction(4, 5))
    q_grid = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))
    checked = refined_checked = 0
    for p in product(p_grid, repeat=3):
        for q in product(q_grid, repeat=3):
            certificate = rational_certificate(p, q)
            exact = _enumerated_tv(p, q)
            assert certificate.coarse_tv == _enumerated_partition_tv(p, q, ())
            assert certificate.coarse_tv <= certificate.lower_bound <= exact
            for index in range(3):
                refined = refined_certificate(p, q, (index,))
                assert refined.coarse_tv == _enumerated_partition_tv(p, q, (index,))
                assert certificate.lower_bound <= refined.lower_bound == exact
                refined_checked += 1
            checked += 1
    assert (checked, refined_checked) == (729, 2187)

    # These four-coordinate cases also check a genuinely nonfinal refinement.
    examples = (
        ((1, 2, 5, 8), (8, 4, 3, 1)),
        ((2, 4, 6, 8), (1, 3, 5, 7)),
        ((1, 7, 3, 9), (2, 2, 8, 6)),
        ((9, 6, 6, 2), (1, 4, 4, 8)),
    )
    for p_numerators, q_numerators in examples:
        p = tuple(Fraction(value, 10) for value in p_numerators)
        q = tuple(Fraction(value, 10) for value in q_numerators)
        previous = rational_certificate(p, q).lower_bound
        exact = _enumerated_tv(p, q)
        for revealed in ((0,), (0, 2)):
            refined = refined_certificate(p, q, revealed)
            assert refined.coarse_tv == _enumerated_partition_tv(p, q, revealed)
            assert previous <= refined.lower_bound <= exact
            previous = refined.lower_bound
        assert previous == exact
    return checked, refined_checked


def check_infinitesimal_counterexample() -> InfinitesimalCertificate:
    """Verify every fraction displayed for the three-coordinate local obstruction."""
    p = (Fraction(2, 5), Fraction(1, 10), Fraction(1, 400))
    direction = (ZERO, Fraction(9, 10), Fraction(1, 10))
    slopes = tuple(vi / (pi * (1 - pi)) for pi, vi in zip(p, direction))
    assert slopes == (ZERO, Fraction(10), Fraction(16000, 399))
    assert sum((ai * pi for ai, pi in zip(slopes, p)), ZERO) == Fraction(439, 399)

    certificate = infinitesimal_certificate(p, direction)
    exact_derivative = _enumerated_score_derivative(p, direction)
    assert exact_derivative == Fraction(3951, 4000)
    assert certificate.count_derivative == Fraction(11853, 20000)
    assert certificate.homogeneous_derivative == Fraction(110889, 160000)
    assert all(layer.reserve == 0 for layer in certificate.layers)
    assert certificate.lower_bound / certificate.homogeneous_derivative == Fraction(3512, 4107)
    assert Fraction(3512, 4107) < Fraction(8, 9)
    assert exact_derivative / certificate.homogeneous_derivative == Fraction(17560, 12321) > 1

    layer = certificate.layers[1]
    assert layer.mass == Fraction(4203, 10000)
    assert layer.mean == Fraction(634, 1401)
    assert layer.lower == Fraction(-439, 399)
    assert layer.upper == Fraction(39)
    assert layer.moment_surplus == Fraction(-35965, 79857)
    return certificate


def check_positive_common_mass_covariance() -> None:
    """Verify the separate counterexample to general common-mass negative dependence."""
    p = (Fraction(9, 10), Fraction(3, 5), Fraction(3, 5))
    q = (Fraction(1, 10), Fraction(2, 5), Fraction(2, 5))
    common = tuple(min(a, b) for a, b in zip(_cube_probabilities(p), _cube_probabilities(q)))
    total = sum(common, ZERO)
    assert total == Fraction(1, 5)
    first = second = joint = ZERO
    for bits, mass in zip(product((0, 1), repeat=3), common):
        first += mass * bits[1]
        second += mass * bits[2]
        joint += mass * bits[1] * bits[2]
    covariance = joint / total - first * second / total**2
    assert covariance == Fraction(1, 100)


def main() -> int:
    if not __debug__:
        raise RuntimeError("Run without -O: this validation script uses assertions.")
    started = perf_counter()
    singleton_count = check_singleton_exactness()
    general_count, refined_count = check_general_pairs_and_refinement()
    counterexample = check_infinitesimal_counterexample()
    check_positive_common_mass_covariance()
    print(f"PASS: {singleton_count} singleton certificates equal exact product TV.")
    print(f"PASS: {general_count} general pairs and {refined_count} exact three-coordinate refinements.")
    print("PASS: four additional four-coordinate refinement chains.")
    print(
        "PASS: infinitesimal counterexample: product=3951/4000, "
        f"count={counterexample.count_derivative}, "
        f"homogeneous={counterexample.homogeneous_derivative}; "
        "certified ratio=3512/4107 < 8/9."
    )
    print("PASS: normalized common mass has covariance 1/100 in the stated example.")
    print(f"All exact-arithmetic checks completed in {perf_counter() - started:.2f} seconds.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
