# Sharp singleton binomial amalgamation

Consolidated working draft, 10 November 2026. Author: Christopher D. Long.

## Contents

- `singleton_amalgamation_draft_2026-11-10.tex`: self-contained LaTeX source (standard article class, inline bibliography).
- `singleton_amalgamation_draft_2026-11-10.pdf`: compiled, visually checked 15-page draft.
- `audit_singleton.py`: reproducible diagnostic script.
- `audit_singleton.log`: output from the executed diagnostic run.

## Main result

For every integer n >= 1 and p,q,a,b in [0,1], the overlap of the pooled degree-(n+1) binomials is at least (1-|a-b|) times the source degree-n binomial overlap. The draft proves the unordered statement and classifies every equality case.

## Consolidation and strengthening

The original October LaTeX note was recovered and its maximum-principle, target-tie, clipping, and boundary arguments were audited directly. They are reproduced in the draft, so the singleton conclusion no longer depends on an uninspected handoff summary.

The longest scalar estimate in XS-left is replaced by a harmonic-conjugate/logarithmic-mean argument, proving the stronger bound t D0 <= (d+1)(x+y)/k. The right quadratic-cone theorem receives an explicit positive remainder. Consequently, source-tie curvature is strict, including a one-sided likelihood region with some inactive ranks. A reset term strengthens the common-component inequality. Further consequences include strict arbitrary-offset dilution and fixed-mean sample-size monotonicity.

The general two-block inequality, H89, the stronger adjacent-threshold conjecture, and maximality of the quadratic cone are not claimed.

## Build

```sh
pdflatex -interaction=nonstopmode -halt-on-error singleton_amalgamation_draft_2026-11-10.tex
pdflatex -interaction=nonstopmode -halt-on-error singleton_amalgamation_draft_2026-11-10.tex
```

No external BibTeX database is required. The final compilation reported no undefined references or overfull/underfull boxes.

## Diagnostics

```sh
python -m pip install mpmath sympy
python audit_singleton.py
```

Recorded runtime environment: Python 3.13.5, mpmath 1.3.0, sympy 1.14.0. Deterministic RNG seed: 2026111011.

Executed checks: 31,000 exact rational configurations across the logarithmic-mean, cone, ordered/unordered singleton, equality, and reset-reserve tests; 1,500 source ties at 90 decimal digits; and 100 independent direct-tail curvature checks. All passed. The source-tie batch contained 1,453 two-sided support tests, including 66 inactive ranks in the one-sided region. Symbolic identities were checked separately. Finite numerical tests are diagnostics, not proofs.

The proof is analytic and self-contained, but the draft has not been formally verified or externally refereed.

## Prior internal source notes

- kontorovich_dilution_and_ties_20261010.tex
- kontorovich_handoff_addendum_2026-11-10.md
- xs_right_quadratic_proof_2026-11-10.md

These remain unpublished project materials and are identified as such in the bibliography. The public contextual citation is Kontorovich, TV homogenization inequalities, arXiv:2601.04079v3 (25 February 2026), whose abstract page and HTML were checked during this consolidation.
