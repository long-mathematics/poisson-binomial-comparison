# Lean status: Bernoulli homogenization

The [paper](bernoulli-homogenization.tex) states the unrestricted inequality
`V ≥ (8/9)H`, its strictness when `H > 0`, and sharpness. The Lean work in
this ledger is a partial formalization. In particular, neither the general
inequality nor its general strictness has been proved in Lean here.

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
- `HomogenizationExtremal` proves that the paper's two-coordinate rational
  function is at least `8/9`, with equality at `1/2`, and verifies the
  simplification of the original function on its stated domain. This scalar
  minimum alone does not prove the product comparison.

## Audit of the order reduction

For `Δ = ∑(pᵢ - qᵢ) > 0`, put `A = ∑ max(pᵢ - qᵢ, 0)` and `t = Δ/A`.
Then `0 < t ≤ 1`. Let `tᵢ = t` at positive gaps and `0` otherwise. The
channel which retains an input bit with probability `tᵢ` and otherwise
resamples from `Bernoulli(qᵢ)` fixes the lower law and maps the upper law to
the product with parameters `qᵢ + tᵢ(pᵢ - qᵢ)`. These are ordered above
`q`, preserve the original upper sum, and remain in `[0,1]`; a common channel
contracts total variation. The construction also covers `qᵢ = 0` or `1`.
When `Δ = 0`, the averaged laws agree. Exchanging the laws handles negative
gaps. This is a hand audit of the reduction, not a verification of the rest
of the paper. The Lean declarations above separately formalize the vector and
Boolean-channel ingredients; see their statements for their exact scope.

## Remaining work

The next steps are to assemble and check the reduction against the repository's
subset representation of product TV, formalize the ordered inequality and
strictness, and establish sharpness. The paper's random-deletion construction,
two-adjacent-atoms lemma, extreme- and interior-threshold bounds, and their
boundary cases are not covered by the declarations listed above. No complete
independent audit of the paper is claimed.

## Reproduction

Use the Lean and mathlib versions pinned at the repository root. Build the
modules with `lake build` and run `python3 -B scripts/audit_lean.py`. A source
scan is not a substitute for checking the axioms of the resulting declarations
or comparing their statements with the paper.
