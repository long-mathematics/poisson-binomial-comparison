# Lean status: Bernoulli homogenization

The [paper](bernoulli-homogenization.tex) states the unrestricted inequality
`V ≥ (8/9)H`, its strictness when `H > 0`, and sharpness. The Lean work in
this ledger is a partial formalization. In particular, neither the general
inequality nor its general strictness has been proved in Lean here.
An [independent two-coordinate check](TWO_DIMENSIONAL_AUDIT.md) gives a
non-strict paper-and-pencil proof. The same non-strict case is also proved in
Lean by `eightNinthsHomogenizationBound_two`.
The [external-input audit](EXTERNAL_LEAN_INPUTS.md) records an independently
replayed Hoeffding comparison and identifies the work needed to reuse it.

## Checked components

- `Homogenization` defines the original product distance and the product
  distance after each vector is averaged separately, states the non-strict and
  strict claims as propositions, and proves the direct zero- and
  one-dimensional cases. The definitions use the existing finite product
  weights and permit parameters that are not coordinatewise ordered.
- `HomogenizationOrder` constructs an ordered upper parameter vector with the
  same sum as the original upper vector whenever the total gap is positive.
- `HomogenizationKernel` proves contraction of finite signed mass by a
  stochastic kernel and constructs the independent Bernoulli resampling
  channel, including its contraction theorem for Boolean outcome vectors.
- `HomogenizationBridge` identifies Boolean and subset product TV and proves
  the positive-gap reduction to an ordered pair with the same means and no
  larger product TV.
- `HomogenizationReduction` proves the unrestricted `8/9` bound follows from
  the bound for all coordinatewise ordered pairs. It does not prove that
  ordered-pair bound.
- `HomogenizationExtremal` proves that the paper's two-coordinate rational
  function is at least `8/9`, with equality at `1/2`, and verifies the
  simplification of the original function on its stated domain. This scalar
  minimum alone does not prove the product comparison.
- `HomogenizationSharpness` proves the two-coordinate example has
  `V = 2ε/3` and `H = 3ε/4 − ε²/4`, and its ratio tends to `8/9` as
  `ε` tends to zero. It proves no uniform two-coordinate coefficient can
  exceed `8/9`; this is the sharpness direction only.
- `HomogenizationAdjacentArithmetic` checks the displayed rational identity
  and its nonnegativity for the first discrete-convexity step in the
  two-adjacent-atoms argument. It does not prove that argument's lemma.
- `FixedMeanAdjacentAtoms` proves that every feasible fixed mean admits a
  minimizer of a weighted adjacent-atom objective whose interior parameters are
  all equal. `AdjacentAtomDecomposition` identifies its count law as a
  deterministic shift plus a homogeneous binomial block. Neither result
  establishes the paper's further reduction to two endpoint candidates.
- The separate [Hoeffding replay](hoeffding-replay/) connects an external
  same-mean CDF comparison to this project's upper-tail definition and proves
  `H ≤ V` in the paper's straddling-means case, including strictness of the
  `8/9` bound when `H > 0`. It is not part of the default build and does not
  prove the full `8/9` bound.
- The separate [RealRooted replay](realrooted-replay/) proves that a
  nonnegative, nonzero weighted mixture of single-factor deletion polynomials
  is real-rooted, including repeated roots and constant factors. For normalized
  weights it also proves nonnegative coefficients and value one, supplying
  Harper's hypotheses. The bridge to the deleted-sum law remains to be checked.
- `HomogenizationTwoDimensional` proves the exact homogenized distance formula
  for ordered pairs, the midpoint product-deviation bound, and the original-TV
  max lower bound used by the independent two-coordinate check. It does not
  itself prove the `8/9` bound. `HomogenizationScalarComparison` checks the
  final scalar comparison; `HomogenizationTwoDimensionalBound` assembles these
  components to prove the unrestricted two-coordinate `8/9` bound.

## Audit of the order reduction

For `Δ = ∑(pᵢ - qᵢ) > 0`, put `A = ∑ max(pᵢ - qᵢ, 0)` and `t = Δ/A`.
Then `0 < t ≤ 1`. Let `tᵢ = t` at positive gaps and `0` otherwise. The
channel which retains an input bit with probability `tᵢ` and otherwise
resamples from `Bernoulli(qᵢ)` fixes the lower law and maps the upper law to
the product with parameters `qᵢ + tᵢ(pᵢ - qᵢ)`. These are ordered above
`q`, preserve the original upper sum, and remain in `[0,1]`; a common channel
contracts total variation. The construction also covers `qᵢ = 0` or `1`.
Lean checks this positive-gap reduction for the original product TV. When
`Δ = 0`, Lean also checks that the averaged laws agree. It handles negative
gaps by exchanging the laws and combines all three cases into a conditional
ordered-to-unrestricted implication. This is not a verification of the rest of
the paper.

An independent symbolic check of the displayed logarithmic derivative in the
paper's constants calculation reproduces its numerator
`(2z−1)k² + z(2−3z)k − 2z²(1−z)`, as well as the displayed values at `z=1/2`
and of its first derivative at `z=1`. This checks those algebraic identities,
not the subsequent monotonicity argument.

## Remaining work

The next steps are to formalize the ordered inequality and strictness. The paper's
random-deletion construction,
two-adjacent-atoms lemma, extreme- and interior-threshold bounds, and their
boundary cases are not covered by the declarations listed above. No complete
independent audit of the paper is claimed.

## Reproduction

Use the Lean and mathlib versions pinned at the repository root. Build the
modules with `lake build`, run `python3 -B scripts/audit_lean.py`, and inspect
the output of `lake env lean scripts/AuditHomogenization.lean`. A source scan
is not a substitute for checking declaration axioms or comparing statements
with the paper.
