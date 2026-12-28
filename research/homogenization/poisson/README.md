# Poisson homogenization

Let $D$ denote total variation between the original products of Poisson laws with rates $\lambda_i$ and $\mu_i$. Let $H$ denote total variation between the corresponding powers of the uniform mixtures. Revealing the sampled indices gives $H_{\rm lab}\ge H$.

## Two sources

The [revised proof](two/poisson-two-revised.pdf) gives the sharp two-source constant $c_2=0.907678204167848\ldots$. Section 5 contains the corrected interpolation allowance. Section 8 checks the exact value and transcendence argument. The [supporting calculations](two/) include the boundary analysis and [reproduction instructions](two/README.md).

**Open question.** Does $D\ge c_2 H$ hold for every finite list of Poisson pairs?

## Three or more sources

### Mixed triples with unequal slopes

[Finite changes with unequal Poisson likelihood slopes](finite-changes/finite-changes.pdf) proves $D\ge .908H_{\rm lab}$ for any triple with two Poisson midpoints $x_i=(\lambda_i+\mu_i)/2$ in $[5,32]$ and an arbitrary third binary experiment. There is **no cutoff on the changes** and no relation required between the two slopes. A counterexample to two-source extremality among triples can therefore have at most one midpoint in this interval.

The proof combines the [small-change theorem](unequal-slopes/unequal-slopes.pdf), a [finite comparison at all testing thresholds](finite-changes/) and the Poisson affinity bound. Both computer-assisted steps include replay instructions. The stronger labelled bound implies the comparison with labels shown only at positive counts.

[Intermediate rates](intermediate/poisson-intermediate.pdf) proves $D\ge .909H_{\rm lab}$ for triples when each changing pair has geometric mean at least 2.4. It also gives $D\ge .909H_+$ for $(0,t),(a,b),(a,b)$ with $\min(a,b)\le1681$, where $H_+$ reveals labels only at positive counts. The [verification files](intermediate/) cover the finite changes and the Fourier estimates. The one-exception result below covers the repeated-pair family above 1681 at coefficient .908.

### One unrestricted experiment

[Poisson homogenization with one unrestricted source](one-exception/poisson-one-exception.pdf) proves $D>0.908H_{\rm lab}$ for $D>0$ under either of two sufficient conditions. Choose any one source to exempt and index it first. Ignore unchanged pairs in both tests.

1. **Log gaps.** Put $s^2=\sum_{i=2}^n(\sqrt{\lambda_i}-\sqrt{\mu_i})^2$. Each remaining pair has positive endpoints and its absolute log ratio is at most $s/30$. The test is vacuous if no changing pair remains.
2. **Lower bounds on rates.** Both endpoints of every remaining changing pair meet the threshold in the table. This test can succeed even when the log-gap test fails.

| Changing pairs after exemption | Three sources | Four or more sources |
| --- | ---: | ---: |
| Any number | 1,681 | 1,369 |
| Exactly one | 1,225 | 961 |

In particular, a counterexample must have at least two changing pairs with an endpoint below the first-row threshold. The proof conditions on total Gaussian signal before deleting observations, then bounds the error of replacing Poisson factors by Gaussian shifts.

### All changing sources at moderate rates

[Poisson homogenization at high rates](high-rate/poisson-high-rate.pdf) proves $H\le H_{\rm lab}\le(1+0.26/R)D$ for every $n$ when every changing pair has $\sqrt{\lambda_i\mu_i}\ge R\ge 5/2$. There is no condition on unchanged pairs or on log ratios. At $R=2.56$ this gives $D>c_2H$. Hence **a counterexample to $D\ge c_2H$ must contain a changing pair with $\sqrt{\lambda_i\mu_i}<2.56$**. Each word is compared with its symmetrization, whose distance is concave in the label counts. An exact identity writes the log transform of any word as a convex combination of single-source log transforms with the same total signal, so H\"older's inequality reduces the comparison to one source. The [certificate](high-rate/) decides every test in Arb ball arithmetic.

### Several one-sided sources

[Poisson homogenization with several one-sided sources](one-sided/poisson-one-sided.pdf) proves $D>0.908H$ when at least two sources are one-sided (exactly one rate zero). Every other changing pair must have both rates at least 900, or absolute log ratio at most $s/21$. If only one-sided pairs change, then $H\le D$. The proof collapses the one-sided sources to erasure experiments, so labels at count zero stay hidden. That is necessary: the list $(0,t),(t,0),(r,r)$ has $D/H_{\rm lab}\to 9/14$. The [certificate](one-sided/) decides every test in Arb ball arithmetic.

### Low rates by projection to Bernoulli outcomes

[A Bernoulli projection bound](bernoulli-projection/poisson-bernoulli-projection.pdf) proves $D\ge\rho_nH$ for every $n$ whenever the event that all counts are zero is an optimal test for $H$. Here $\rho_n$ is the exact Bernoulli constant at the extreme threshold and $\rho_n\ge\rho_3=0.92495\ldots>c_2$ for $n\ge3$. The proof is analytic. It covers some low-rate lists far from the extremals and gives a weaker bound for any other event. See the [scope and numerical illustrations](bernoulli-projection/).

## Verification

The [high-rate certificate](high-rate/README.md) replays in about ninety seconds and the [one-sided certificate](one-sided/README.md) in about two minutes. The [source and instructions](one-exception/) cover the interval certificate and rational Fourier estimates. The two interval runs used the same implementation with different compilation settings. The second run enabled undefined-behavior checks and reproduced the first log byte for byte. These are computer-assisted research notes. The Lean formalization elsewhere in this repository concerns a different comparison theorem.
