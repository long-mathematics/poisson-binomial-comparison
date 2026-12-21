# Gaussian homogenization

## [The sharp Gaussian homogenization constant](hexagon/gaussian.pdf)

Write $D$ for the total variation distance between the original products and $H$ for the distance after sampling independently from the average laws. For univariate Gaussian pairs with arbitrary means and variances,

$$
\inf_{n\ge 1,\ H>0} \frac{D}{H}=\frac{2e}{e+\pi}=0.9277611105\ldots .
$$

Two sources approach the infimum and no finite list attains it. For every $n\ge3$, the estimate $H\le H_{\rm lab}\le1.0778D$ gives the strictly larger lower bound $5000/5389$ on the ratio. Here the labelled experiment reveals each sampled index. This estimate extends to Gaussian vectors in every finite dimension when $n\ge5$, including singular covariance matrices.

| Source count | Proof | Method |
| --- | --- | --- |
| Two | [Paper](gaussian-two-source.pdf) · [TeX](gaussian-two-source.tex) | Analytic comparison of two copies with a reversed pair |
| Three | [Note](three/gaussian-three.pdf) · [Code and transcript](three/) | Computer-assisted verification for three scalar sources |
| Four and above | [Paper](all/gaussian-all.pdf) · [Code and transcript](all/) | Separate checks for 4 through 15 and one uniform check for all larger counts |

The [combined manuscript](hexagon/) includes all three arguments · [Hexagon 2612.05537](https://hexagonmath.org/2612.05537). The [certificate review](audit/) checks both programs with alternate arithmetic and proves the small-attenuation bounds separately using exact rational arithmetic. The exact constants for fixed $n\ge3$ and the vector comparison for two through four sources remain open here.

## [Gaussian homogenization with many sources](many/gaussian-many.pdf)

The [earlier note and checks](many/) cover reversed pairs and give the stronger factor $1.076$ for lists satisfying the diffuse attenuation condition.

## [The sharp constant for homogenizing two Gaussian sources](gaussian-two-source.pdf)

Research draft, 15 December 2026. Run pdflatex twice on gaussian-two-source.tex with an ordinary TeX Live installation including Latin Modern, microtype and the AMS packages. The bibliography is included in the source.

### Supplementary checks for two sources

Run `python check_gaussian.py` with Python 3.10 or later and SciPy. The script checks the power series coefficients and the Wallis recurrence through degree 200 with rational arithmetic. It compares the Gaussian derivative formulas with finite differences of noncentral chi-square probabilities and a one-dimensional quadrature. It also compares the gamma derivative ratio with finite differences of incomplete gamma and beta functions and checks agreement at shape one half.

The argument in the paper is analytic and does not require the script. The numerical comparisons are diagnostics.
