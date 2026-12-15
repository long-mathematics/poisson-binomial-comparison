# A factor of two for total variation homogenization

The source file is self-contained. Run pdflatex twice on homogenization-bounds.tex. A standard TeX Live installation with Latin Modern, microtype and the AMS packages suffices.

## Checks

* check_poisson.py uses rational arithmetic from the Python standard library to verify the two strict numerical bounds in Section 6. It encloses the exponential by consecutive Taylor sums and bounds every product at all four interval corners.
* checkweights.py and checkdel.py use NumPy to test the disk and deletion inequalities numerically on randomly sampled inputs. The disk test uses Gauss–Legendre quadrature for an intermediate upper bound. These tests do not certify inequalities over the full domain.
* check_three.py uses Python standard-library fractions to test the replacement and averaging argument of Appendix A on 1,000 random triples of discrete experiments.
* search.py uses NumPy and SciPy differential evolution to search a restricted class of four active binary experiments in dimensions 4, 5 and 6 with source labels revealed. The other sources are uninformative. Each active score takes values a and -b with probabilities b/(a+b) and a/(a+b). Both the linearized ratio and the exact product ratio are considered. The objective is negative amplification. This search is exploratory, with no global guarantee. Run it separately from the proof checks. search-output.txt records the original exploratory run.

The mathematical bounds are derived in the paper. The exact unrestricted value for all dimensions remains open in this draft.
