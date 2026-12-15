# Total variation after homogenization

For each of two hypotheses, draw one observation independently from each of $n$ sources. Homogenization replaces these draws with $n$ independent draws from the average law under that hypothesis. Write $D$ for the original total variation distance and $H$ for the distance after homogenization.

$$
D=\operatorname{TV}\left(\bigotimes_i P_i,\bigotimes_i Q_i\right),
\qquad H=\operatorname{TV}\left(\bar P^{\otimes n},\bar Q^{\otimes n}\right),
\qquad \bar P=\frac{1}{n}\sum_i P_i,\quad \bar Q=\frac{1}{n}\sum_i Q_i.
$$

The sharp constant $c_n$ is the infimum of $D/H$ over the stated family with $H>0$. A bound $D\ge c_n H$ allows an increase in total variation by a factor of at most $1/c_n$.

## Papers

| Paper | Status | Files |
| --- | --- | --- |
| The sharp total variation bound for Bernoulli homogenization | [Hexagon 2612.02359v1](https://hexagonmath.org/2612.02359v1) | [PDF](bernoulli/bernoulli-homogenization.pdf) · [TeX](bernoulli/bernoulli-homogenization.tex) |
| A factor of two for total variation homogenization | Research draft | [PDF](general/homogenization-bounds.pdf) · [TeX](general/homogenization-bounds.tex) · [Checks](general/) |
| The sharp constant for homogenizing two Gaussian sources | Research draft | [PDF](gaussian/gaussian-two-source.pdf) · [TeX](gaussian/gaussian-two-source.tex) · [Checks](gaussian/) |

## Results and open questions

| Family | Number of sources | Result |
| --- | --- | --- |
| Bernoulli | All | $\inf_n c_n=c_2=8/9$ |
| Arbitrary probability laws | Two or three | $c_2=2/3$ and $c_3=9/14$ |
| Arbitrary probability laws | All | $1/2\le\inf_n c_n\le9/14$ |
| Gaussian location family with fixed covariance | All | $c_n=1$ |
| Univariate Gaussian, arbitrary means and variances | Two | $c_2=2e/(e+\pi)$ |
| Exponential, arbitrary rates | Two | $c_2=2e^2/(e^2+8)$ |

The Gaussian draft proves the matching lower bound for the two-source example in Section 6 of the general draft. Its key comparison bounds the distance between two copies of one experiment by $\pi/e$ times the distance with one copy reversed. Opposite small changes in scale at widely separated means approach equality in the homogenization bound.

For gamma laws with fixed shape $\alpha>0$ and arbitrary rates the Gaussian draft also gives

$$
c_2(\alpha)=\frac{2}{1+R_\alpha},\qquad
R_\alpha=\frac{2\pi}{\Gamma(\alpha+1/2)^2}
\left(\frac{\alpha}{e}\right)^{2\alpha}.
$$

The constant increases strictly from $2/3$ to $1$. Shape $1/2$ recovers the Gaussian value and shape $1$ gives the exponential value.

Two questions remain open here. Does $D\ge(9/14)H$ hold for arbitrary laws in every dimension? Does $D\ge [2e/(e+\pi)]H$ hold for every number of univariate Gaussian sources with variable means and variances?

## Reproduction

Run `latexmk -pdf` on the desired TeX file from its own directory with a standard TeX Live installation. Each paper includes its bibliography. From this directory, run the following with Python 3.10 or later, NumPy and SciPy, with assertions enabled.

```sh
python gaussian/check_gaussian.py
python general/check_poisson.py
python general/check_three.py
python general/checkweights.py
python general/checkdel.py
```

The [Gaussian checks](gaussian/README.md) and [general checks](general/README.md) distinguish exact finite calculations from numerical tests. The Bernoulli proof is analytic and requires no scripts. The repository's [Lean formalization](../../FORMALIZATION_STATUS.md) concerns the original comparison theorem only.

For earlier approaches see the [Kontorovich investigations](../kontorovich/) and [product experiments](../product-experiments/).
