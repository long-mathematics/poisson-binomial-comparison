# Gaussian homogenization

## [Gaussian homogenization with many sources](many/gaussian-many.pdf)

The [many-source note and verification code](many/) show that reversed pairs of Gaussian experiments have the same sharp constant across all source counts as two sources, $2e/(e+\pi)$. A second theorem covers unpaired lists with diffuse attenuation. Three arbitrary Gaussian sources remain an open case.

## [The sharp constant for homogenizing two Gaussian sources](gaussian-two-source.pdf)

Research draft, 15 December 2026. Run pdflatex twice on gaussian-two-source.tex with an ordinary TeX Live installation including Latin Modern, microtype and the AMS packages. The bibliography is included in the source.

### Supplementary checks for two sources

Run `python check_gaussian.py` with Python 3.10 or later and SciPy. The script checks the power series coefficients and the Wallis recurrence through degree 200 with rational arithmetic. It compares the Gaussian derivative formulas with finite differences of noncentral chi-square probabilities and a one-dimensional quadrature. It also compares the gamma derivative ratio with finite differences of incomplete gamma and beta functions and checks agreement at shape one half.

The argument in the paper is analytic and does not require the script. The numerical comparisons are diagnostics. The exact constants proved here concern two sources. The extension to arbitrary source counts for Gaussians with variable variances is open in this draft.
