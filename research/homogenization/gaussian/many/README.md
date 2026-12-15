# Gaussian homogenization with many sources

Christopher D. Long, 15 December 2026 · [PDF](gaussian-many.pdf) · [TeX](gaussian-many.tex) · [Two-source paper](../gaussian-two-source.pdf)

Write $D$ for the original product total variation and $H$ for the distance after homogenization. Revealing the sampled source indices gives a distance $H_{\rm lab}\ge H$.

* **Reversed pairs.** Ignore uninformative sources when forming pairs. Match each $(P,Q)$ with $(Q,P)$, allowing an invertible affine map applied to both laws of the second source. For $n\ge3$ counting all sources, $H_{\rm lab}\le1.0778D$. Since $1.0778<(1+\pi/e)/2$, the sharp infimum of $D/H$ over paired lists of all lengths with $H>0$ is the two-source value $2e/(e+\pi)$.
* **Diffuse attenuation.** If $8\max_i x_i(t)\le\sum_i x_i(t)$ for all $t\ge0$, then $H_{\rm lab}\le1.076D$. Section 2 defines the logarithmic attenuations $x_i$. For example, this holds if each experiment occurs at least eight times, allowing affine changes and reversals.

The later [all-source paper](../all/) treats arbitrary univariate Gaussian lists. The constants for the two classes above need not be sharp for any fixed $n\ge3$. The proof uses the checks below and has not been formally verified or independently reviewed.

## Reproducing the checks

Run the following commands from the directory containing this file. Use
C++17 with IEEE binary64 arithmetic, round to nearest, correctly rounded
square root, and no fast math or floating-point contraction. The Python
check requires only Python 3 and its standard library. Leave assertions enabled.

```sh
set -e
g++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off certificate.cpp -o certificate
./certificate 0 0 16
./certificate 1 0 16
./certificate 2 0 16
python3 diffuse.py
```

Each C++ command checks 16 spline segments with data from params.h.
The first argument selects three sources, four or five sources, or at least
six sources, respectively. The next two arguments give the segment range,
including the start and excluding the end. Disjoint ranges may run separately.

The initial lines bound the three interpolants near zero. Each ok line gives
the case number, segment number, number of boxes visited including internal
nodes, and maximum depth. All 48 segments must pass. Each invocation must
finish with exit status zero. The Python script verifies the scalar estimate
by exact rational bounds on 4,600 intervals and checks the auxiliary endpoint
inequalities. The file checks.txt records the outputs from the original run.

## Building the note

With a TeX distribution including latexmk, run the following command.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode gaussian-many.tex
```

The PDF build is independent of the mathematical checks.
