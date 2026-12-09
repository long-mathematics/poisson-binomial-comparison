# Statistical experiments and the Poisson–binomial benchmark

Research draft, November 2026. The benchmark and equality hypotheses are those of the repository manuscript. The discussion of tied cells uses an interior tied count, in particular dimension at least three in its rigidity argument. The proposed quantum and stability extensions have not been formally audited.

Throughout, write $B_n(\Delta)$ for the exact benchmark in our Poisson–binomial theorem. Thus, if $j=\lfloor n/2\rfloor$, choose $a>b$ satisfying
$$
a-b=\frac{\Delta}{n},
\qquad
a^j(1-a)^{n-j}=b^j(1-b)^{n-j},
$$
and set
$$
B_n(\Delta)=
\operatorname{TV}\bigl(\operatorname{Bin}(n,a),\operatorname{Bin}(n,b)\bigr).
$$
The existing theorem identifies this as the exact minimum for both the ordered Bernoulli tail comparison and Bernoulli product total variation. 

The results below are deductions from that theorem. I am not claiming that their literature novelty has been established, or that these extensions have already been formalized.

## 1. An exact theorem for arbitrary product measures

Let $P_i,Q_i$ be probability measures on arbitrary measurable spaces, and put
$$
P=\bigotimes_{i=1}^nP_i,\qquad
Q=\bigotimes_{i=1}^nQ_i,\qquad
\delta_i=\operatorname{TV}(P_i,Q_i),\qquad
\Delta=\sum_{i=1}^n\delta_i.
$$

Then
$$
\boxed{\operatorname{TV}(P,Q)\ge B_n(\Delta).}
\tag{1}
$$

This is sharp over all product experiments, since the extremizing Bernoulli examples are included.

There is a stronger operational formulation. For each coordinate choose a positive Hahn set $A_i$ for $P_i-Q_i$, so that
$$
P_i(A_i)-Q_i(A_i)=\delta_i.
$$
Define the count
$$
N(x)=\sum_{i=1}^n\mathbf 1_{A_i}(x_i).
$$
Then
$$
\boxed{
\max_{1\le k\le n}
\bigl[P(N\ge k)-Q(N\ge k)\bigr]
\ge B_n(\Delta).
}
\tag{2}
$$

Thus **one deterministic bit per observation, followed by a threshold on their count, achieves the exact universal guarantee**.

### Proof and attribution

Set $p_i=P_i(A_i)$ and $q_i=Q_i(A_i)$. The coordinate maps $x_i\mapsto\mathbf 1_{A_i}(x_i)$ send the two product measures to Bernoulli products with
$$
p_i-q_i=\delta_i.
$$
Apply the original theorem to these bits, then use data processing.

This reduction is already present in Kontorovich’s *On the tensorization of the variational distance*, Lemma 2. The appropriate contribution is the sharp consequence and its structural refinements; the reduction itself should be credited to the existing literature. 

For equal-prior hypothesis testing, (1) says that the largest possible optimal error under the constraint $\sum_i\delta_i=\Delta$ is exactly
$$
\frac{1-B_n(\Delta)}2.
$$
That gives the theorem a direct interpretation as an exact least-favorable-experiment result.

## 2. All extremizers are binary experiments with conditional noise

Here is the more substantive extension.

Assume $n\ge3$ and $0<\Delta<n$. Equality in (1) holds **if and only if** there is a single common extremizing Bernoulli pair $(a,b)$, and, for each coordinate, mutually singular probability measures $R_i^+,R_i^-$, such that
$$
\boxed{
\begin{aligned}
P_i&=aR_i^++(1-a)R_i^-,\\
Q_i&=bR_i^++(1-b)R_i^-.
\end{aligned}
}
\tag{3}
$$

The common pair is the one from the original equality classification: for even $n$, $a=(1+\Delta/n)/2$, $b=(1-\Delta/n)/2$; for odd $n$, either of the two reflected central-switch pairs is permitted. 

The measures $R_i^\pm$ can vary freely with $i$. Thus the observations themselves need not be identically distributed. Their information about the hypothesis must nevertheless be identical:

1. Draw the canonical Bernoulli bit.
2. Given that bit, sample from $R_i^+$ or $R_i^-$.
3. This conditional sampling rule is the same under both hypotheses.

Because $R_i^+\perp R_i^-$, the bit can be recovered from the observation. Each coordinate experiment is therefore statistically equivalent to the canonical Bernoulli experiment.

In particular, every extremizer satisfies
$$
\delta_1=\cdots=\delta_n=\frac{\Delta}{n},
$$
and its coordinate likelihood ratios take only the two values
$$
\frac ab,\qquad \frac{1-a}{1-b}.
$$

### Why equality forces this structure

The decisive feature is the **central count at which the two binomial masses tie**.

Equality in
$$
\operatorname{TV}(P,Q)
\ge
\operatorname{TV}\!\left(
\bigotimes_i\operatorname{Ber}(p_i),
\bigotimes_i\operatorname{Ber}(q_i)
\right)
\ge B_n(\Delta)
$$
first forces $p_i=a,q_i=b$ for all $i$.

Let $j$ be the tied count for the chosen branch, and put
$$
w=a^j(1-a)^{n-j}=b^j(1-b)^{n-j}>0.
$$
For a binary word $z$, write
$$
C_z=\prod_i A_i^{z_i},
\qquad A_i^1=A_i,\quad A_i^0=A_i^c.
$$
Every cylinder with $|z|=j$ has
$$
P(C_z)=Q(C_z)=w.
$$

Equality in total variation under the partition into these cylinders means that there can be no cancellation of positive and negative signed mass inside any cylinder. On a cylinder whose total signed mass is zero, this forces
$$
P|_{C_z}=Q|_{C_z}.
$$

After normalizing and taking coordinate marginals, we obtain
$$
P_i(\,\cdot\mid A_i^{z_i})
=
Q_i(\,\cdot\mid A_i^{z_i}).
$$
Since $1\le j\le n-1$, there are tied words containing either value of every coordinate. The conditional laws therefore agree on both cells, giving (3).

Conversely, (3) generates the observations from their bits by a common Markov kernel, and mutual singularity lets us recover the bits. Data processing in both directions gives equality.

This proof works on arbitrary measurable spaces: it uses only normalized restrictions to positive-probability sets.

### A quantitative version

Suppose the Hahn probabilities are already the canonical ones:
$$
P_i(A_i)=a,\qquad Q_i(A_i)=b.
$$
Let
$$
\varepsilon=\operatorname{TV}(P,Q)-B_n(\Delta),
$$
and measure the residual distinction inside each cell by
$$
d_i^+=\operatorname{TV}\bigl(P_i(\cdot\mid A_i),Q_i(\cdot\mid A_i)\bigr),
$$
$$
d_i^-=\operatorname{TV}\bigl(P_i(\cdot\mid A_i^c),Q_i(\cdot\mid A_i^c)\bigr).
$$
Write
$$
\tau=\binom nj w
$$
for the common probability of the tied count.

Then, for every coordinate $i$,
$$
\boxed{
\varepsilon\ge
\tau\left[
\frac jn\,d_i^+
+\frac{n-j}{n}\,d_i^-
\right].
}
\tag{4}
$$

To see this, each tied cylinder contributes exactly
$$
w\,\operatorname{TV}\!\left(
\bigotimes_\ell P_\ell(\cdot\mid A_\ell^{z_\ell}),
\bigotimes_\ell Q_\ell(\cdot\mid A_\ell^{z_\ell})
\right)
$$
to the information lost by retaining only the bits. This is at least $w d_i^{z_i}$. Sum over tied words and count how often $z_i=1$ or $0$.

So additional distinguishing information inside a cell has an explicit cost above the sharp benchmark.

There is also an approximation statement. Choose
$$
R_i^+=P_i(\cdot\mid A_i),\qquad
R_i^-=Q_i(\cdot\mid A_i^c),
$$
and construct $P_i^*,Q_i^*$ from (3). Then
$$
\operatorname{TV}(P_i,P_i^*)+\operatorname{TV}(Q_i,Q_i^*)
=(1-a)d_i^-+bd_i^+
\le C\,\frac{\varepsilon}{\tau},
$$
where
$$
C=\max\left\{\frac{nb}{j},\frac{n(1-a)}{n-j}\right\}<1.
$$
For even $n$, $C=1-\Delta/n$.

### What survives without exactly canonical probabilities?

A qualitative stability theorem follows too. For fixed $n$, with $\Delta$ in a compact subinterval of $(0,n)$, sufficiently small excess forces the experiment close to a family of the form (3), uniformly over the underlying spaces.

The argument has two parts:

- Compactness of the Bernoulli parameter cube and the existing equality classification force the compressed parameters close to a canonical pair.
- Cylinders that are tied at that nearby pair have nearly equal positive masses. Small data-processing loss then forces their conditional laws close together.

**The remaining quantitative problem is to determine an explicit, preferably optimal, stability rate for the Bernoulli parameters themselves.** Once that is proved, the cylinder argument transfers it to arbitrary experiments.

## 3. Bounded random variables: a sharp positive theorem and a precise obstruction

There are two useful ways to extend the theorem beyond Bernoulli observations.

### Full observation vectors

Let $X_1,\dots,X_n$ be independent, and let $Y_1,\dots,Y_n$ be independent, with all variables in $[0,1]$. Then
$$
\boxed{
\operatorname{TV}\bigl(\mathcal L(X_1,\ldots,X_n),
                      \mathcal L(Y_1,\ldots,Y_n)\bigr)
\ge
B_n\!\left(\sum_i|\mathbb EX_i-\mathbb EY_i|\right).
}
\tag{5}
$$

Apply the same randomized rounding kernel
$$
x\longmapsto\operatorname{Ber}(x)
$$
to each observation. The output parameters are its expectations. Flip the output bit in coordinates with a negative mean gap, and apply the Bernoulli theorem.

More generally, the same statement holds for arbitrary observations equipped with measurable scores $\phi_i\in[0,1]$, using their score-expectation gaps. Sharpness follows from the original endpoint Bernoulli examples.

### A deterministic common-threshold theorem

Suppose additionally that
$$
X_i\succeq_{\mathrm{st}}Y_i
\quad\text{for every }i,
\qquad
\Delta=\sum_i(\mathbb EX_i-\mathbb EY_i).
$$
Then there exist **one common threshold** $t\in(0,1]$ and an integer $k$ such that
$$
\boxed{
\Pr\!\left(\sum_i\mathbf1_{\{X_i\ge t\}}\ge k\right)
-
\Pr\!\left(\sum_i\mathbf1_{\{Y_i\ge t\}}\ge k\right)
\ge B_n(\Delta).
}
\tag{6}
$$

The proof is particularly clean. Define
$$
g_i(t)=\Pr(X_i\ge t)-\Pr(Y_i\ge t)\ge0.
$$
The layer-cake identity gives
$$
\int_0^1\sum_i g_i(t)\,dt=\Delta.
$$
Hence some $t$ satisfies $\sum_i g_i(t)\ge\Delta$. At that threshold the indicators are ordered independent Bernoullis, so the original theorem and monotonicity of $B_n$ prove (6).

This is sharp, and requires no external randomization.

### The raw-sum extension fails

The assertion obtained by replacing the Bernoulli sums with arbitrary bounded sums is false, even under coordinatewise stochastic domination.

Take independent coordinates under each hypothesis with
$$
\begin{aligned}
X_1&\overset d=Y_1\overset d=\frac23\operatorname{Ber}(1/2),\\
X_2&\overset d=\operatorname{Ber}(r),
&
Y_2&\overset d=\frac13\operatorname{Ber}(r),\\
X_3&\overset d=1-\frac13\operatorname{Ber}(r),
&
Y_3&\overset d=1-\operatorname{Ber}(r).
\end{aligned}
$$
All variables lie in $[0,1]$, and $X_i\succeq_{\mathrm{st}}Y_i$. Their total mean gap is
$$
\Delta=\frac{4r}{3}.
$$

An exact enumeration gives
$$
\operatorname{TV}\!\left(\sum_iX_i,\sum_iY_i\right)
=
\sup_t\left[
\Pr\!\left(\sum_iX_i\ge t\right)
-\Pr\!\left(\sum_iY_i\ge t\right)
\right]
=
\frac{r(1+r)}2.
$$
At $r=1/10$,
$$
\Delta=\frac2{15},\qquad
\operatorname{TV}\!\left(\sum_iX_i,\sum_iY_i\right)=0.055,
$$
whereas
$$
B_3(2/15)
=
\frac2{135}\left(2+\sqrt{\frac{2696}{675}}\right)
\approx0.0592373.
$$

The small-gap comparison makes the obstruction especially transparent:
$$
\frac{\operatorname{TV}(\sum X_i,\sum Y_i)}{\Delta}
\longrightarrow\frac38
<
\frac49=B_3'(0).
$$

The full observation vector retains information that scalar summation can merge. The threshold-count theorem identifies a statistic for which the sharp guarantee does survive.

This example uses different support endpoints under the two hypotheses in two coordinates. It does not settle the separate problem of weighted Bernoulli sums with the same prescribed weights.

## 4. A quantum extension, with classical extremizers

For finite-dimensional density matrices, write
$$
D(\rho,\sigma)=\frac12\|\rho-\sigma\|_1.
$$
Set
$$
\delta_i=D(\rho_i,\sigma_i),\qquad
\Delta=\sum_i\delta_i.
$$
Then
$$
\boxed{
D\!\left(\bigotimes_i\rho_i,\bigotimes_i\sigma_i\right)
\ge B_n(\Delta).
}
\tag{7}
$$

For each coordinate, measure the positive spectral subspace $E_i$ of $\rho_i-\sigma_i$. The outcome probabilities satisfy
$$
p_i-q_i
=\operatorname{Tr}\bigl(E_i(\rho_i-\sigma_i)\bigr)
=\delta_i.
$$
These local measurements therefore produce the required Bernoulli experiment. Measurement contracts trace distance, so the original theorem applies. This is the standard local Holevo–Helstrom measurement used in binary state discrimination. 

Diagonal qubit states attain the bound.

The equality classification is stronger:

> For $n\ge3$ and $0<\Delta<n$, equality holds precisely when, for a common canonical pair $(a,b)$,
> $$
> \boxed{
> \rho_i=a\tau_i^++(1-a)\tau_i^-,
> \qquad
> \sigma_i=b\tau_i^++(1-b)\tau_i^-,
> }
> $$
> where $\tau_i^+,\tau_i^-$ have orthogonal supports.

In particular,
$$
[\rho_i,\sigma_i]=0
$$
for every coordinate. Every extremizing pair is classical in the information it carries about the hypothesis.

### Why noncommuting extremizers are excluded

Let
$$
H=\bigotimes_i\rho_i-\bigotimes_i\sigma_i,
$$
and let $\Pi_z$ be the product projections corresponding to the binary outcomes.

Equality between the trace distance and the measured total variation means that the positive and negative parts of $H$ cannot both contribute to the same outcome. On a central tied outcome,
$$
\operatorname{Tr}(\Pi_zH)=0,
$$
so both contributions vanish. Consequently,
$$
H\Pi_z=0.
$$

Diagonal compression and partial traces then identify the normalized diagonal blocks of $\rho_i$ and $\sigma_i$, just as tied cylinders identify the classical conditional laws.

There is one extra step. Since $E_i$ is a spectral projection of $\rho_i-\sigma_i$, the off-diagonal blocks of $\rho_i$ and $\sigma_i$ coincide. Compressing $H$ between a tied word and the word obtained by changing one coordinate multiplies that common off-diagonal block by a nonzero scalar. The identity $H\Pi_z=0$ therefore forces the block to vanish.

This proves the orthogonal-block representation.

The resulting interpretation is precise: local binary measurements and a count threshold attain the universal worst-case guarantee, and all exact least-favorable quantum experiments reduce to the same classical binary structure.

## 5. The harder generalization: retain every marginal distance

The most promising next extremal problem is
$$
F_n(\delta_1,\ldots,\delta_n)
=
\inf_{\operatorname{TV}(P_i,Q_i)=\delta_i}
\operatorname{TV}\!\left(\bigotimes_iP_i,\bigotimes_iQ_i\right).
$$

The Hahn reduction gives an exact finite-dimensional formulation:
$$
\boxed{
F_n(\boldsymbol\delta)
=
\min_{0\le q_i\le1-\delta_i}
\operatorname{TV}\!\left(
\bigotimes_i\operatorname{Ber}(q_i+\delta_i),
\bigotimes_i\operatorname{Ber}(q_i)
\right).
}
\tag{8}
$$

Our existing theorem determines its lower envelope:
$$
\boxed{
B_n(\Delta)
=
\min_{\sum_i\delta_i=\Delta}F_n(\boldsymbol\delta).
}
\tag{9}
$$

Thus $F_n$ retains the heterogeneity discarded by the aggregate constraint. For $n\ge3$ and an interior total gap, the equality classification already implies
$$
F_n(\boldsymbol\delta)>B_n\!\left(\sum_i\delta_i\right)
$$
whenever the gaps are not all equal.

The same $F_n$ is the infimum for quantum product states with prescribed local trace distances: local optimal measurements give the lower bound, and diagonal states attain the classical infimum.

### An exact region can already be characterized

Relabel so that $\delta_1=\max_i\delta_i$. I obtained and checked the following criterion:
$$
\boxed{
F_n(\boldsymbol\delta)=\delta_1
\quad\Longleftrightarrow\quad
\delta_1\ge1-\prod_{i=2}^n(1-\delta_i).
}
\tag{10}
$$

This completely describes when projection onto the strongest coordinate gives the best possible universal lower bound.

For $n=2$, it immediately yields
$$
F_2(\delta_1,\delta_2)=\max(\delta_1,\delta_2).
$$
For $n=3$,
$$
\boxed{
F_3(\delta_1,\delta_2,\delta_3)=\delta_1
\iff
\delta_1\ge\delta_2+\delta_3-\delta_2\delta_3.
}
\tag{11}
$$

Outside this region, independence forces a strict improvement over the largest marginal distance.

### Sufficiency: explicit boundary extremizers

Take
$$
(p_1,q_1)=(1,1-\delta_1),\qquad
(p_i,q_i)=(\delta_i,0)\quad(i\ge2).
$$
The two product laws have only one common support point. Their overlap is
$$
\min\left\{
\prod_{i=2}^n(1-\delta_i),\,1-\delta_1
\right\}.
$$
Under the condition in (10), this is $1-\delta_1$, so product TV equals $\delta_1$.

### Necessity: a likelihood-range inequality

For interior Bernoulli parameters define
$$
\alpha_i=\frac{p_i}{q_i},\qquad
\beta_i=\frac{1-q_i}{1-p_i},
\qquad
g(A,B)=\frac{(A-1)(B-1)}{AB-1}.
$$
Then
$$
\delta_i=g(\alpha_i,\beta_i).
$$

If the product TV equals $\delta_1$, projecting onto coordinate $1$ loses no TV. The product signed mass must consequently have the sign prescribed by that coordinate. Evaluating the extreme likelihood ratios gives
$$
\alpha_1\ge\prod_{i=2}^n\beta_i,
\qquad
\beta_1\ge\prod_{i=2}^n\alpha_i.
$$
Since $g$ is increasing in both arguments,
$$
\delta_1\ge
g\!\left(\prod_{i=2}^n\alpha_i,\prod_{i=2}^n\beta_i\right).
$$

Now put
$$
k(A,B)=1-g(A,B)=\frac{A+B-2}{AB-1}.
$$
The elementary inequality
$$
k(AC,BD)\le k(A,B)k(C,D)
$$
holds for $A,B,C,D\ge1$. For completeness, after cross multiplication and writing
$$
a=A-1,\ b=B-1,\ c=C-1,\ d=D-1,
$$
the numerator of the difference is
$$
(ad-bc)^2
+a^2d^2(b+c+bc)
+b^2c^2(a+d+ad)\ge0.
$$

Induction therefore gives
$$
g\!\left(\prod_{i=2}^n\alpha_i,\prod_{i=2}^n\beta_i\right)
\ge1-\prod_{i=2}^n(1-\delta_i),
$$
proving necessity. Zero-gap coordinates can be removed, and boundary parameters are covered by the limiting forms
$$
g(\infty,B)=1-\frac1B,\qquad
g(A,\infty)=1-\frac1A.
$$
The Bernoulli parameter box is compact, so outside the region in (10), the inequality $F_n>\max_i\delta_i$ is strict.

### What remains to solve

I have not obtained a formula for $F_3$ outside (11). But it has a concrete small-dimensional structure.

The likelihood-ratio decision region is an increasing subset of $\{0,1\}^3$. Therefore the objective in (8) is the maximum of the probability differences associated with the **18 nonconstant increasing Boolean functions** on three bits. At fixed $\boldsymbol\delta$, each difference is at most quadratic in $q_1,q_2,q_3$: the cubic terms cancel.

So the next problem is an explicit compact minimization of a maximum of 18 quadratic polynomials. That is a tractable starting point for identifying branches, boundary transitions, and exact extremizers.
