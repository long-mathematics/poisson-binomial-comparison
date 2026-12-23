# External Lean inputs for Bernoulli homogenization

These are candidate dependencies, not claims that the `8/9` comparison is
already formalized. The current project is pinned to Lean 4.36.0. The
optional [Hoeffding replay](hoeffding-replay/) checks one external application
separately from the default build.

## Hoeffding comparison

Google DeepMind's [formal-papers v4.36.0 source](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Distributions/PoissonBinomialExtremal/HoeffdingBound.lean)
proves `ProbabilityTheory.binomial_real_Iic_le_poissonBinomial_real_Iic`.
For a nonempty finite family of parameters in `[0,1]`, with mean sum `S`, it
states that the same-mean binomial CDF at `k` is at most the heterogeneous
Poisson-binomial CDF when `S ≤ k < n`. The manuscript uses this comparison
and its reflected counterpart. The optional replay identifies the external
measure-based CDF with this repository's finite subset sums and proves the
corresponding upper-tail comparison and its reflection. It also proves `H ≤ V`
when the two means straddle a maximizing homogeneous threshold, as well as
strictness of the `8/9` bound there when `H > 0`.

On 2026-12-23, the exact three upstream `PoissonBinomialExtremal` source files
from commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86` were replayed in an
isolated Lean 4.36.0 project with mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
and TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. The target built,
and `#print axioms` on the theorem reported only `propext`,
`Classical.choice`, and `Quot.sound`. The checked files were byte-compared
against that upstream commit. This audit does not cover every declaration in
the external projects.

## Real-root factorization

[HarperDarroch.lean at the same release](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/GeneratingFunction/HarperDarroch.lean)
provides `ProbabilityTheory.pgf_poissonBinomialMeasure_harperUnitParams` and
`ProbabilityTheory.poissonBinomialMeasure_harperUnitParams_real_singleton`.
They turn a real-splitting polynomial with nonnegative coefficients and value
one at `1` into a finite Bernoulli parameter family with the corresponding
generating function and atoms. Their statements were inspected; this module
has not yet been replayed in the scratch audit. In particular, these theorems
*assume* that the polynomial splits. They do not themselves prove that the
random-deletion mixture polynomial is real-rooted, including repeated-root and
boundary cases.

[RealRooted](https://github.com/PerAlexandersson/RealRooted/tree/a145860f9961af13764d8e9d4ecf38aa23d39c3a)
also targets Lean 4.36. Its `strictInterl_self_X_sub_C_mul` says a nonzero
real-splitting polynomial interlaces the product with a real linear factor;
it does not assume simple roots. Its `StrictInterl.weightedSum_right_of_nonneg`
proves real-rootedness of an appropriate nonnegative weighted family with a
common interleaver, positive leading coefficients and a positive weight. The
full Bernoulli product is a candidate common interleaver for its one-factor-
deleted products; a constant factor needs the reflexive interlacing case.
The separate [RealRooted replay](realrooted-replay/) applies these results to
the single-factor deletion family with nonnegative weights and at least one
positive weight, including constant factors and repeated roots. The theorem
and the external declarations it uses compiled in Lean 4.36 and reported only
`propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`. The
replay also proves nonnegative coefficients and value one for normalized
weights, assembling Harper's hypotheses. The remaining bridge must identify
the polynomial's coefficients with the random-deletion law and apply Harper's
factorization.

## Remaining gaps and versions

The external fixed-mean results apply to a single lower-tail CDF. They do not
directly establish the paper's weighted two-adjacent-atoms endpoint comparison,
the random-deletion probability-law bridge, or the threshold-specific `8/9`
estimates. Those remain open in this development.

The project now targets Lean/mathlib 4.36.0, matching the external release
replayed above. The connection is currently an optional package, not part of
the main library build. The
[current formal-papers release](https://github.com/google-deepmind/formal-papers/tree/bad099820035dac0f20e8ee86ef297a3174c1c3e)
uses Lean 4.37.0; the 4.36.0 release remains available at the pinned commit above.
