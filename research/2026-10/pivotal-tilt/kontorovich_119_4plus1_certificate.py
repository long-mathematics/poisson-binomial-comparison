#!/usr/bin/env python3
"""Exact certificate for the 119-style proof of 4+1 binomial amalgamation.

This script uses exact SymPy rational arithmetic.  It checks the algebraic
identities and all nontrivial univariate positivity certificates used in the
new rank-two proof.  Rank four follows by complementation; ranks one, three,
and five are supplied by the previously proved extreme/central lemmas.

The script is a certificate checker, not a numerical sampler.
"""

from __future__ import annotations

import sympy as sp

z, t = sp.symbols("z t", real=True)
r = sp.Rational(3, 5)
c_low = sp.Rational(13, 16)


def B(u: sp.Expr) -> sp.Expr:
    return 1 + u + u**2


def D(u: sp.Expr) -> sp.Expr:
    return (1 + u) * (1 + u**2)


def gap(u: sp.Expr) -> sp.Expr:
    return (1 - u**3) / D(u)


def level(u: sp.Expr) -> sp.Expr:
    return 4 * u**3 * B(u) ** 3 / D(u) ** 4


def tied_tv(u: sp.Expr) -> sp.Expr:
    return (1 - u) * B(u) ** 4 / D(u) ** 3


def slope(u: sp.Expr) -> sp.Expr:
    e = u**4 + 2 * u**3 + 6 * u**2 + 2 * u + 1
    return 12 * u**2 * B(u) ** 3 / (D(u) ** 2 * e)


def bernstein_coefficients_unit(poly: sp.Expr, var: sp.Symbol) -> list[sp.Expr]:
    """Coefficients in the degree-n Bernstein basis on [0,1]."""
    p = sp.Poly(sp.expand(poly), var)
    n = p.degree()
    power = [p.nth(i) for i in range(n + 1)]
    return [
        sp.factor(
            sum(
                power[i] * sp.binomial(k, i) / sp.binomial(n, i)
                for i in range(k + 1)
            )
        )
        for k in range(n + 1)
    ]


def bernstein_coefficients_interval(
    poly: sp.Expr, var: sp.Symbol, left: sp.Rational, right: sp.Rational
) -> list[sp.Expr]:
    transformed = sp.expand(poly.subs(var, left + (right - left) * t))
    return bernstein_coefficients_unit(transformed, t)


def sign_changes_descending(poly: sp.Expr, var: sp.Symbol) -> int:
    coeffs = [v for v in sp.Poly(poly, var).all_coeffs() if v != 0]
    signs = [sp.sign(v) for v in coeffs]
    return sum(signs[i] != signs[i - 1] for i in range(1, len(signs)))


C = level(z)
L = gap(z)
tau = tied_tv(z)
R0 = sp.factor(1 - tau - C)
Delta = sp.cancel(L + R0 / (4 * C))

# ---------------------------------------------------------------------------
# A. Fully interior singleton minimizer: exact certificate from the first note.
# ---------------------------------------------------------------------------

# A1. High-z feasibility branch: R0 >= C L for z >= 3/5.
high_difference = sp.factor(R0 - C * L)
high_num = sp.factor(sp.together(high_difference).as_numer_denom()[0] / z**3)
assert sign_changes_descending(high_num, z) == 1
assert high_num.subs(z, 0) < 0
assert high_num.subs(z, r) > 0

# A2. Low-z comparison point: Delta <= L((13/16)z) for z <= 3/5.
gap_difference = sp.factor(gap(c_low * z) - Delta)
gap_num = sp.factor(sp.together(gap_difference).as_numer_denom()[0])
gap_poly = sp.factor(-gap_num / z)
assert sign_changes_descending(gap_poly, z) == 1
assert gap_poly.subs(z, 0) < 0
assert gap_poly.subs(z, r) < 0

# A3. Supporting-slope inequality on [0,3/5].
slope_difference = sp.factor(slope(c_low * z) - 4 * C)
slope_num = sp.factor(sp.together(slope_difference).as_numer_denom()[0])
slope_poly = sp.factor(slope_num / (16 * z**2))
slope_bernstein_low = bernstein_coefficients_interval(
    slope_poly, z, sp.Rational(0), r
)
assert len(slope_bernstein_low) == 19
assert all(v > 0 for v in slope_bernstein_low)

# A4. Monotonicity of the outer-tie slope.
slope_derivative = sp.factor(sp.diff(slope(z), z))
positive_factor_8 = (
    2 * z**8
    + 9 * z**7
    + 24 * z**6
    + 43 * z**5
    + 60 * z**4
    + 43 * z**3
    + 24 * z**2
    + 9 * z
    + 2
)
assert sp.simplify(
    slope_derivative
    - 12
    * z
    * (1 - z)
    * B(z) ** 2
    * positive_factor_8
    / (
        (1 + z) ** 3
        * (1 + z**2) ** 3
        * (z**4 + 2 * z**3 + 6 * z**2 + 2 * z + 1) ** 2
    )
) == 0

# A5. Rank-two source tail growth up to q*=5Q/4 on the low-z branch.
Q = z**3 / D(z)
q_star = sp.Rational(5, 4) * Q
K_low = sp.cancel(
    Delta**2
    + 3 * Delta * q_star
    - 2 * Delta
    + 3 * q_star**2
    - 4 * q_star
    + 1
)
K_low_num = sp.factor(sp.together(K_low).as_numer_denom()[0])
K_low_poly = sp.factor(K_low_num / z**2)
K_low_bernstein = bernstein_coefficients_interval(
    K_low_poly, z, sp.Rational(0), r
)
assert len(K_low_bernstein) == 23
assert all(v > 0 for v in K_low_bernstein)
assert q_star.subs(z, r) == sp.Rational(135, 1088) < sp.Rational(1, 8)

# A6. Exact canonical slack identity.
delta_source, eta = sp.symbols("delta_source eta", real=True)
assert sp.simplify(
    (
        (1 - C)
        + C * eta
        - (tau + C * L)
        - (R0 + 4 * C * (L - delta_source))
    ).subs(eta, 5 * L - 4 * delta_source)
) == 0

# ---------------------------------------------------------------------------
# B. Common-offset diagonal: the only remaining support after KKT reduction.
# ---------------------------------------------------------------------------

# B1. The comparison point g(z) lies to the left of the source tie y:
#     L(g(z)) >= (5/4)L(z), for 3/5 <= z <= 1.
g = (5 * z - 1) / 4
diag_gap_difference = sp.factor(gap(g) - sp.Rational(5, 4) * L)
diag_gap_num, diag_gap_den = sp.together(diag_gap_difference).as_numer_denom()
expected_gap_num = 5 * (z - 1) ** 2 * (
    25 * z**4 + 35 * z**3 + 48 * z**2 - 13 * z + 1
)
assert sp.factor(diag_gap_num - expected_gap_num) == 0
assert diag_gap_den.subs(z, r) > 0 and diag_gap_den.subs(z, 1) > 0
# The quartic is manifestly positive for z>=3/5 because 48 z^2-13 z>0.

# B2. Supporting-slope inequality s(g(z)) >= 4 C(z) on [3/5,1].
diag_slope_difference = sp.factor(slope(g) - 4 * C)
diag_slope_num = sp.factor(
    sp.together(diag_slope_difference).as_numer_denom()[0]
    / (16 * (z - 1) ** 2)
)
diag_slope_bernstein = bernstein_coefficients_interval(
    diag_slope_num, z, r, sp.Rational(1)
)
assert len(diag_slope_bernstein) == 19
assert all(v > 0 for v in diag_slope_bernstein)

# B3. On 0 <= u <= q*=5Q/4, the rank-two fixed-gap derivative stays
#     nonnegative for d=(5/4)L(z), z in [3/5,1].
d = sp.Rational(5, 4) * L
q_star_diag = sp.Rational(5, 4) * Q
derivative_margin = sp.factor(4 - (3 * d + 6 * q_star_diag))
assert sp.simplify(
    derivative_margin - (z**2 + 15 * z + 1) / (4 * (z**2 + 1))
) == 0

K_diag = sp.factor(
    d**2
    + 3 * d * q_star_diag
    - 2 * d
    + 3 * q_star_diag**2
    - 4 * q_star_diag
    + 1
)
K_diag_num, K_diag_den = sp.together(K_diag).as_numer_denom()
P6 = z**6 - 8 * z**5 + 8 * z**4 + 9 * z**3 + 8 * z**2 - 8 * z + 1
assert sp.factor(K_diag_num - P6) == 0
assert sp.factor(K_diag_den - 16 * (z + 1) ** 2 * (z**2 + 1) ** 2) == 0
P6_bernstein = bernstein_coefficients_interval(P6, z, r, sp.Rational(1))
assert all(v > 0 for v in P6_bernstein)

# B4. Side-boundary constants used by the fixed-rank Hoeffding window.
F_two_fifths = sp.Rational(2072, 3125)
C_three_fifths = sp.factor(C.subs(z, r))
assert C_three_fifths < 1 - F_two_fifths
assert (1 / D(z)).subs(z, r) == sp.Rational(125, 272) > sp.Rational(2, 5)
assert Q.subs(z, r) == sp.Rational(27, 272) < sp.Rational(1, 5)

print("All exact identities and positivity certificates passed.")
print(f"interior low-z slope Bernstein degree: {len(slope_bernstein_low)-1}")
print(f"interior source-growth Bernstein degree: {len(K_low_bernstein)-1}")
print(f"diagonal high-z slope Bernstein degree: {len(diag_slope_bernstein)-1}")
print(f"diagonal basin Bernstein degree: {len(P6_bernstein)-1}")
