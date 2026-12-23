# External Lean inputs for Bernoulli homogenization

These are candidate dependencies, not claims that the `8/9` comparison is
already formalized. The current project remains pinned to Lean 4.34.0; no
external theorem below is imported into its build yet.

## Hoeffding comparison

Google DeepMind's [formal-papers v4.36.0 source](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Distributions/PoissonBinomialExtremal/HoeffdingBound.lean)
proves `ProbabilityTheory.binomial_real_Iic_le_poissonBinomial_real_Iic`.
For a nonempty finite family of parameters in `[0,1]`, with mean sum `S`, it
states that the same-mean binomial CDF at `k` is at most the heterogeneous
Poisson-binomial CDF when `S ≤ k < n`. The manuscript uses this comparison
and its reflected counterpart; identifying the external measure-based CDFs
with this repository's finite subset sums remains to be proved.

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

## Remaining gaps and versions

The external fixed-mean results apply to a single lower-tail CDF. They do not
directly establish the paper's weighted two-adjacent-atoms endpoint comparison,
the random-deletion real-rootedness step, or the threshold-specific `8/9`
estimates. Those remain open in this development.

An isolated port of the current project to Lean/mathlib 4.36.0 built after
compatibility edits; this has not been merged or connected to the external
library. The [current formal-papers release](https://github.com/google-deepmind/formal-papers/tree/bad099820035dac0f20e8ee86ef297a3174c1c3e)
uses Lean 4.37.0. A version upgrade should be decided after testing the target
toolchain, its dependency integration and the representation bridge together.
