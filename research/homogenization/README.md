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
| Gaussian homogenization with many sources | Research note, computer-assisted | [PDF](gaussian/many/gaussian-many.pdf) · [TeX](gaussian/many/gaussian-many.tex) · [Certificates](gaussian/many/) |
| Homogenizing three arbitrary Gaussian sources | Research note, computer-assisted | [PDF](gaussian/three/gaussian-three.pdf) · [TeX](gaussian/three/gaussian-three.tex) · [Certificates](gaussian/three/) |
| The sharp Gaussian homogenization constant | [Hexagon 2612.05537](https://hexagonmath.org/2612.05537) | [PDF](gaussian/hexagon/gaussian.pdf) · [TeX](gaussian/hexagon/gaussian.tex) · [Certificate review](gaussian/audit/) |
| The two-source Poisson homogenization constant | Revised research note | [PDF](poisson/two/poisson-two-revised.pdf) · [Checks](poisson/two/) |
| Poisson homogenization with one unrestricted source | Research note, computer-assisted | [PDF](poisson/one-exception/poisson-one-exception.pdf) · [Checks](poisson/one-exception/) |
| Poisson homogenization with several one-sided sources | Research note, computer-assisted | [PDF](poisson/one-sided/poisson-one-sided.pdf) · [Checks](poisson/one-sided/) |
| Poisson homogenization at high rates | Research note, computer-assisted | [PDF](poisson/high-rate/poisson-high-rate.pdf) · [Checks](poisson/high-rate/) |
| A Bernoulli projection bound for Poisson homogenization | Research note | [PDF](poisson/bernoulli-projection/poisson-bernoulli-projection.pdf) · [Notes](poisson/bernoulli-projection/) |

## Results and open questions

| Family | Number of sources | Result |
| --- | --- | --- |
| Bernoulli | All | $\inf_n c_n=c_2=8/9$ |
| Arbitrary probability laws | Two or three | $c_2=2/3$ and $c_3=9/14$ |
| Arbitrary probability laws | All | $1/2\le\inf_n c_n\le9/14$ |
| Gaussian location family with fixed covariance | All | $c_n=1$ |
| Univariate Gaussian, arbitrary means and variances | All | $\inf_n c_n=c_2=2e/(e+\pi)$ |
| Univariate Gaussian, arbitrary means and variances | At least three | $c_n\ge 5000/5389$ |
| Gaussian vectors, arbitrary means and covariances | At least five | $c_n\ge 5000/5389$ |
| Univariate Gaussian, diffuse attenuation | Any satisfying the condition below | $H\le 1.076D$ |
| Exponential, arbitrary rates | Two | $c_2=2e^2/(e^2+8)$ |
| Poisson | Two | $c_2=0.907678204167848\ldots$ |
| Poisson | At least three, under [either sufficient condition](poisson/) | $D>0.908H_{\rm lab}$ for $D>0$ |
| Poisson | At least three, two or more one-sided, [rate conditions](poisson/) | $D>0.908H$ |
| Poisson | Any, every changing pair with $\sqrt{\lambda\mu}\ge R\ge5/2$ | $D\ge H_{\rm lab}/(1+0.26/R)$ |
| Poisson | At least three, all counts zero an optimal test for $H$ | $D\ge\rho_nH$, $\rho_n\ge0.92495$ |

Whether the two-source Poisson constant holds for all source counts is open. The [Poisson notes](poisson/) give the rate conditions, the argument with one unrestricted source and instructions for replaying both sets of checks.

The two-source Gaussian draft proves the matching lower bound for the example in Section 6 of the general draft. Its key comparison bounds the distance between two copies of one experiment by $\pi/e$ times the distance with one copy reversed. Opposite small changes in scale at widely separated means approach equality in the homogenization bound.

The [three-source proof](gaussian/three/) and the [all-source paper](gaussian/all/) give a strict gap for every larger source count. In the ranges in the table, the bound $5000/5389$ follows from $H\le H_{\rm lab}\le 1.0778D$, where the labelled experiment also reveals each sampled index. The result includes singular Gaussian laws.

The [many-source note](gaussian/many/) allows the reversed pairs to differ from one another. The diffuse bound requires no pairing. At every frequency, each source must contribute at most one eighth of the total logarithmic attenuation defined in Section 2. Both bounds hold even when each sampled source index is revealed.

For gamma laws with fixed shape $\alpha>0$ and arbitrary rates the two-source draft also gives

$$
c_2(\alpha)=\frac{2}{1+R_\alpha},\qquad
R_\alpha=\frac{2\pi}{\Gamma(\alpha+1/2)^2}
\left(\frac{\alpha}{e}\right)^{2\alpha}.
$$

The constant increases strictly from $2/3$ to $1$. Shape $1/2$ recovers the Gaussian value and shape $1$ gives the exponential value.

Open questions include whether $D\ge(9/14)H$ holds for arbitrary laws at every source count, whether the sharp scalar Gaussian bound extends to Gaussian vectors for two through four sources, and the sharp Gaussian constants for each fixed $n\ge 3$.

## Reproduction

Run `latexmk -pdf` on the desired TeX file from its own directory with a standard TeX Live installation. Each paper includes its bibliography. From this directory, run the following with Python 3.10 or later, NumPy and SciPy, with assertions enabled.

```sh
python gaussian/check_gaussian.py
python general/check_poisson.py
python general/check_three.py
python general/checkweights.py
python general/checkdel.py
```

Run the Gaussian certificates separately with Python 3 and a C++17 compiler. Both checks below are needed for the all-source result.

```sh
python3 gaussian/three/check.py -j 8
python3 gaussian/all/check.py -j 8
```

The [earlier many-source note](gaussian/many/) has its own checks. The [two-source Gaussian checks](gaussian/README.md) and [general checks](general/README.md) distinguish exact finite calculations from numerical tests. The Bernoulli proof is analytic and requires no scripts. The repository's [Lean formalization](../../FORMALIZATION_STATUS.md) concerns the original comparison theorem only.

For earlier approaches see the [Kontorovich investigations](../kontorovich/) and [product experiments](../product-experiments/).
