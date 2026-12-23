# Finite changes with unequal Poisson likelihood slopes

[Proof and audit](finite-changes.pdf) · [LaTeX](finite-changes.tex)

For three sources, leave one binary experiment arbitrary. If the other two are Poisson pairs with arithmetic midpoints in $[5,32]$, then $D\ge .908H_{\rm lab}$ for changes of any size, either orientation, and arbitrary slope ratio. For Poisson triples this also bounds $H_+$ with all zeros pooled, and $H$ with no labels revealed. Two-source extremality outside the proved regions remains open.

## Reproduction

For $s\le .10$ the theorem uses the [small-change proof and its verification](../unequal-slopes/). For $s\ge4.4$ it follows from affinity. For the intervening range use GNU C++17 with OpenMP and signed 128-bit integers, Bash, Python 3.10+ and NumPy. Keep assertions enabled. Run from this directory.

~~~sh
bash run.sh
bash run.sh replay
~~~

Each run replaces the temporary files in the output directory. The two commands include rational checks, the certificate, the correction search and both vertex verifiers. A nonzero exit invalidates the run. Compile the note with Tectonic or a current LaTeX installation.

## Audit record

* [constants.py](constants.py) checks the word multiplicities, curvature allowances, truncation, rounding and outer cutoffs with rational arithmetic.
* [certificate.cpp](certificate.cpp) covers the signal and rate intervals and constructs the comparison experiments. [audit.hpp](audit.hpp) substitutes an alternate probability calculation, sums positive bin differences and uses the rounded prefix path for lower tests. Both use integer arithmetic with undefined-behavior checks. Proposed square roots are checked by squaring.
* [propose.py](propose.py) uses floating point to find a correction. Its estimates are exploratory. [verify.py](verify.py) checks continuity of the cover, grid endpoints and the corrected inequalities with arbitrary-precision integers.
* [audit_vertices.cpp](audit_vertices.cpp) separately checks the stronger inequalities against every extended chord. These checks share the analytic reduction and the product construction. They do not constitute a separate formal proof.

| Range of $65536s$ | Slabs | Vertex checks | Minimum certified slack at least | Extended chord checks |
| --- | ---: | ---: | ---: | ---: |
| 6553 to 9000 | 131 | 561,990 | 0.000295 | 70,299,840 |
| 9000 to 288359 | 558 | 2,393,820 | 0.000380 | 299,445,120 |

Both runs passed. These slack bounds apply to the finite range in the table. No uniform positive slack at the unchanged experiment is claimed.

### SHA-256 of the integer tables

| Run | Table | Digest |
| --- | --- | --- |
| Primary | early | 254ab7bbbf2d0d719d765f59f0fe0872ed012e4f1f1d9a01f6010d886fbb60be |
| Primary | late | 3cb6232a326f759131b1d57e8e1c4628502d4d41bb864847c13fe36765741435 |
| Replay | early | 033e158e2982c6b48a959e4d7f04be67abc2d72cc6c55cf48b93b03761dd19ea |
| Replay | late | 5e9592c5ce77e93c292d8535cd24342d2e4d2b9e1baea3f4af409c681be31178 |
