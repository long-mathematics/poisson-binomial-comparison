# The sharp Gaussian homogenization constant

Christopher D. Long · 15 December 2026 · [PDF](gaussian-all.pdf) · [TeX](gaussian-all.tex)

For finite lists of univariate Gaussian pairs, the infimum of the original product total variation divided by the homogenized total variation is $2e/(e+\pi)$. Two sources approach it. At three or more sources the ratio is at least $5000/5389$ whenever it is defined. The latter bound also holds for Gaussian vectors in arbitrary finite dimension at five or more sources.

## Reading the proof

The main manuscript is gaussian-all.tex. Section 2 explains the two-source limit. The new verification handles every count from four onward. Code 0 stands for all counts at least 16, through interpolation in the reciprocal of the source count. Only count 4 uses the extra scalar bound in Section 8.

The paper refers to an earlier directory in the standalone source package. In this repository the [analytic two-source proof](../gaussian-two-source.pdf) and [its source](../gaussian-two-source.tex) are one level up. The [three-source note and verifier](../three/) are in the adjacent directory. The current manuscript supersedes historical comments about open cases in the earlier notes. See the [combined manuscript](../hexagon/) and [certificate review](../audit/). The proof has not been formally verified.

## Reproduce the verification

Use Python 3 and a C++17 compiler accepting the flags in check.py. The default is g++ and CXX can select the compiler. The arithmetic assumes IEEE binary64, round to nearest, correctly rounded square root, no fast math and no floating-point contraction. The driver builds in a temporary directory. All certificate data are included. No optimization package or network access is needed.

From this directory run

```sh
python3 check.py -j 8
```

Omit the worker option for serial verification. The reference transcript is checks.txt. The opening lines report the 32 large-attenuation bins, the tail check and the five small-attenuation bounds. The 750 middle-range jobs cover 2,496 initial cases. The nine columns give the count code, spline segment, distinguished sign (0 for none), first and last quarter of q (inclusive, numbered from zero), failure count, outer visits, inner visits and slope trials. The last three counts include intermediate work. Task order and the search for slopes can vary across systems. Check the final success line and the exit status.

- params.h chooses the exact decimal spline data in the five params*.h files.
- rigor.h implements the arithmetic enclosures and phase integrals.
- grid.h constructs the source enclosures and harmonic boundary tables.
- verify.cpp verifies the middle range including the interpolation errors.
- small.cpp and ends.cpp check the two ends and the global half-plane bounds.
- check.py checks the initial partition, builds the executables and requires all jobs to pass.

Run the separate three-source certificate from the same working directory.

```sh
python3 ../three/check.py -j 8
```

The [three-source transcript](../three/checks.txt) records the reference output. The two-source proof requires no computation.

## Build the main paper

Use a TeX distribution with pdfLaTeX, latexmk, Latin Modern, microtype, the AMS packages, booktabs, geometry, xcolor and hyperref.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode gaussian-all.tex
```
