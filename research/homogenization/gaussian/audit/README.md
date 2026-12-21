# Gaussian certificate review, 21 December 2026

Run `python3 check.py` for the rational checks and `python3 replay.py -j 8` for the alternate numerical runs. The latter requires a C++17 compiler and reads the adjacent `three` and `all` directories. Temporary build files are removed on exit. The original programs and coefficients are pinned at [95ef03c05fcd](https://github.com/long-mathematics/poisson-binomial-comparison/tree/95ef03c05fcdc1d08bb197f85dfbf1281c2b5eae/research/homogenization/gaussian).

## What was checked

The exact Python test converts decimal spline data to fractions, checks endpoint extensions and certifies the small positive attenuation range by Bernstein subdivision on the unit square in 16X and q. It checks the partitions of the original and alternate transcripts. It does not authenticate a log or establish the middle inequalities by itself. Run the verifiers to recompute them.

The two replacement headers provide independently written arithmetic and elementary-function bounds for the same geometric subdivision, optimization and acceptance logic. This is a numerical cross-check, with shared proof logic. It is neither a second full solver nor a formalization. Both headers retain the original input, interval, branching and interface utilities. The main header evaluates the exponential directly for small negative arguments to avoid loss of precision near the origin.

For nearest binary64, unit roundoff is below 1.12e-16. Basic ball operations allow 5e-16 of the center magnitude and 4e-15 of the radius plus 1e-35. For inversion the perturbation bound is r/(c(c-r)), and for square root it is r/(sqrt(c)+sqrt(c-r)) when c exceeds r. The padded radius covers the positive products, subtractions with relative rounding and divisions in these expressions. The elementary polynomials use the following remainder estimates.

- Exponential through degree 20 on |x| <= 19/32 has remainder at most exp(19/32)(19/32)^21/21! < 1e-22. Squaring five times recovers the original scale.
- Sine through degree 21 on the quarter angle has remainder at most (3.143/4)^23/23! < 1e-22. Use the positive cosine there and the quadruple angle identity.
- After seven hyperbolic halvings use the binomial series for asinh(z)/z through degree 10 in z squared. After four circular halvings use the arctangent series to the same order. Both squared arguments are at most .01 and each tail is below 2e-22.

| Quantity | Reference | Alternate |
| --- | ---: | ---: |
| Three-source middle boxes | 22489120 | 22411088 |
| Three-source tail boxes | 22430 | 22430 |
| Main jobs | 750 | 750 |
| Main inner visits | 810800 | 810800 |
| Main slope trials | 27929258 | 27927442 |

All runs passed on Linux x86-64 with GCC 14.2.0. The unmodified runs agreed with the reference transcripts up to ordering. Wider error margins were also tested separately. Work counts may vary. The mathematical paper gives the bounds underlying the checks.
