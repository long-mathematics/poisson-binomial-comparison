# Homogenizing three arbitrary Gaussian sources

Christopher D. Long · 15 December 2026 · [PDF](gaussian-three.pdf) · [TeX](gaussian-three.tex)

This package accompanies the nine-page research note. For three pairs of univariate Gaussian laws with positive variances the labelled total variation distance after resampling is at most 1.0778 times the original product distance. Projection gives the same bound without labels. The estimate separates three sources from the sharp two-source example. The exact three-source constant remains open. The [all-source paper](../all/) handles four or more sources.

## Reproduce the certificate

From the extracted directory run

```sh
python3 check.py -j 8
```

The driver needs Python 3 and a C++17 compiler (g++ by default, configurable via CXX). Omit -j 8 for serial execution. Use IEEE binary64 arithmetic with rounding to nearest and correctly rounded square root. The driver disables fast math and floating-point contraction. It compiles in a temporary directory, checks the subdivision for complete coverage, and runs both verifiers. No external data or optimization software is required.

The reference run in checks.txt passed all 78 main jobs and four tail checks. It visited 22,489,120 main boxes and 22,430 tail boxes including internal nodes. Branching and trial bounds can vary with the platform. The acceptance inequalities use enclosures, independently of those heuristics.

- params.h gives the exact decimal spline data.
- rigor.h implements arithmetic enclosures and the phase constraint.
- jobs.txt partitions the middle range by spline interval and dyadic endpoints in q.
- verify.cpp handles the middle range and checks the initial spline coefficients.
- tail.cpp handles the four large-attenuation checks.

The analytic estimates and the justification of the algorithms are in gaussian-three.tex. The certificate is computer-assisted and has been [replayed with alternate arithmetic](../audit/). It has not been formally verified. See the [combined paper](../hexagon/) for all source counts.

## Build the paper

Use a LaTeX distribution with latexmk, pdfLaTeX, Latin Modern and the packages listed in the preamble.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode gaussian-three.tex
```
