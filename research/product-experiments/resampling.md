# Retention of product total variation under resampling

November 2026 research note. The strict least-atom argument and the heterogeneous tensorization discussion depend on the stated results of [Kripner, Rozhoň, Šámal, Šindelář and Zámečník](https://hexagonmath.org/pdf/2611.00051v1). The even-dimensional product-TV conclusion uses the benchmark proved in this repository.

The basic operator is

$$
T_\rho h=\rho h+(1-\rho)\mathbb E_\mu h,
$$

where $\mu$ is a fully supported finite probability distribution and $0<\rho<1$.

Put $m=\min_x\mu(x)$. For $1<q<2$, the central theorem reduces a variational problem over arbitrarily many atom values to the family

$$
h_s^a=1-s+\frac{s}{m}\mathbf1_{\{a\}},
\qquad \mu(a)=m,\quad 0\le s\le1.
$$

Define

$$
M_{m,q}(s)=m\left(1+\frac{1-m}{m}s\right)^q+(1-m)(1-s)^q.
$$

Then the sharp one-coordinate Rényi contraction coefficient is

$$
\boxed{
\lambda_*(q,m,\rho)=
\max_{0\le s\le1}
\frac{\log M_{m,q}(\rho s)}
{\log M_{m,q}(s)}
}
$$

with the value at $s=0$ defined as $\rho^2$.

For $q\ge2$, the earlier Abawonse–Hązła–O'Donnell theory already identifies least-atom indicators. The new contribution is the $1<q<2$ range, where the maximizer can be a strictly positive, two-valued *soft* indicator. 

### The key methodological theorem

The paper's Theorem 3.1 is more general than the resampling application.

Suppose $F$ is strictly convex, and

$$
r(t)=\frac{G''(t)}{F''(t)}
$$

is strictly increasing. Among nonnegative random variables $h$ satisfying

$$
\mathbb Eh=1,\qquad \mathbb EF(h)=C,
$$

the maximum of $\mathbb EG(h)$ is attained by placing the high value on one atom of smallest mass, with all other values equal.

The proof has two ingredients:

- A Lagrange-multiplier and boundary-variation argument reduces an optimizer to two levels.
- A strict covariance inequality shows that, at fixed mean and $F$\-moment, reducing the mass of the high level increases the $G$\-moment.

This second ingredient is especially valuable. It gives an actual **comparison between candidate extremizers**, not merely a stationary-point classification.

## 2. First improvement to the paper: a new strict monotonicity theorem

The paper proves that the sharp hypercontractive threshold $\sigma_{p,q}(m)$ increases strictly with $m$. But its main Rényi contraction coefficient admits a complementary monotonicity statement that does not appear explicitly among its main results.

**Proposition.** Fix $1<q<2$ and $0<\rho<1$. Then

$$
\boxed{
m\longmapsto\lambda_*(q,m,\rho)
\quad\text{is strictly decreasing on }(0,1/2].
}
$$

This follows directly from Theorem 3.1 and Lemma 4.2.

**Proof.** Let $0<m_1<m_2<1/2$, and take a nonconstant maximizing profile for $m_2$. Such a profile exists because Lemma 4.2 gives $\lambda_*(m_2)>\rho^2$.

Preserve its mean and $q$\-moment while moving the high value from an atom of mass $m_2$ to an atom of mass $m_1$. The paper's strict mass-comparison argument applies to

$$
F(t)=t^q,\qquad G(t)=(1-\rho+\rho t)^q
$$

because

$$
\frac{G''(t)}{F''(t)}
=\rho^2\left(\frac{t}{1-\rho+\rho t}\right)^{2-q}
$$

is strictly increasing.

The numerator of the Rényi ratio therefore increases strictly while its denominator remains unchanged. Hence

$$
\lambda_*(m_1)>\lambda_*(m_2).
$$

For $m_2=1/2$, the same argument works whenever a nonconstant maximizer exists. Otherwise $\lambda_*(m_2)=\rho^2$, while Lemma 4.2 gives $\lambda_*(m_1)>\rho^2$. This proves the claim.

This is a useful, fully elementary strengthening: **making the rarest atom rarer always weakens Rényi contraction**, strictly, for every $1<q<2$.

It also gives the endpoint behavior

$$
\lim_{m\downarrow0}\lambda_*(q,m,\rho)=1.
$$

Indeed, choosing the normalized least-atom indicator $s=1$ gives

$$
\lambda_*\ge
\frac{
\log\!\left[
m(1-\rho+\rho/m)^q+(1-m)(1-\rho)^q
\right]
}{
(q-1)\log(1/m)
}
\longrightarrow1,
$$

while $\lambda_*<1$.

These statements would fit naturally as a corollary following Theorem 4.3. They are deductions from the manuscript's argument, not independently verified additions to the authors' paper.

## 3. A sharp resampling theorem from your Poisson-binomial comparison

This is the most concrete result in the reverse direction.

Let $P_{\boldsymbol p}$ and $P_{\boldsymbol q}$ be product Bernoulli distributions, with

$$
p_i\ge q_i,\qquad \sum_{i=1}^n(p_i-q_i)=\Delta.
$$

Independently resample each coordinate with retention probability $\rho$, replacing it by a fair Bernoulli bit otherwise. Denote this channel by $K_\rho$.

The transformed parameters are

$$
p_i'=\rho p_i+\frac{1-\rho}{2},
\qquad
q_i'=\rho q_i+\frac{1-\rho}{2}.
$$

They remain ordered, and their total mean gap is exactly $\rho\Delta$.

Your comparison theorem therefore immediately yields the following.

**Theorem (sharp TV retention under fair resampling).** For even $n\ge4$, $0<\Delta<n$, and $0<\rho\le1$,

$$
\boxed{
\min_{\substack{\boldsymbol p\ge\boldsymbol q\\
\sum(p_i-q_i)=\Delta}}
\operatorname{TV}
\left(K_\rho P_{\boldsymbol p},
K_\rho P_{\boldsymbol q}\right)
=B_n(\rho\Delta).
}
$$

Here your exact benchmark is

$$
B_n(d)=\frac{\binom n{n/2}}{2^n}
\int_0^d
\left(1-\frac{u^2}{n^2}\right)^{n/2-1}\,du.
$$

The unique minimizing input pair is

$$
p_i=\frac12+\frac{\Delta}{2n},
\qquad
q_i=\frac12-\frac{\Delta}{2n}
\quad(1\le i\le n).
$$

**Proof.** Your theorem applied to the output probabilities gives the lower bound. The displayed homogeneous complementary input pair maps to the corresponding complementary pair with gap $\rho\Delta$, attaining the lower bound. Uniqueness follows because the resampling map is invertible on Bernoulli parameters whenever $\rho>0$.

This is an exact, sharp **lower bound on distinguishability after noise** within the ordered Bernoulli-product class. It complements ordinary data-processing inequalities, which bound distinguishability from above.

For the extremizing pair, the fraction of total variation retained is

$$
\frac{B_n(\rho\Delta)}{B_n(\Delta)}>\rho
$$

when $n\ge4$, $0<\Delta<n$, and $0<\rho<1$. This follows from the strict concavity of $B_n$, with $B_n(0)=0$.

### An additional least-atom phase transition

The connection becomes more interesting if the replacement bits are biased.

Let the replacement probability in coordinate $i$ be $r_i$, and define

$$
m_*=\min_i\min\{r_i,1-r_i\},
\qquad \delta=\frac{\Delta}{n}.
$$

The output mean gap is still $\rho\Delta$, so the universal bound $B_n(\rho\Delta)$ remains valid. But the bound need not be attainable, because biased resampling may make the required centered output parameters impossible.

For even $n\ge4$, equality is attainable **if and only if**

$$
(1-\rho)\max_i\left|r_i-\frac12\right|
\le \frac{\rho}{2}(1-\delta).
$$

Equivalently,

$$
\boxed{
\rho\ge
\frac{1-2m_*}{2-\delta-2m_*}.
}
$$

This is an exact sharpness criterion. To see it, invert the resampling map at the unique centered output minimizer:

$$
p_i=\frac{\frac12+\frac{\rho\delta}{2}-(1-\rho)r_i}{\rho},
\qquad
q_i=\frac{\frac12-\frac{\rho\delta}{2}-(1-\rho)r_i}{\rho}.
$$

These are valid Bernoulli probabilities precisely under the displayed condition.

If that condition fails, compactness and the uniqueness of your output minimizer imply that the minimum is **strictly greater than** $B_n(\rho\Delta)$.

This produces a sharp phase transition determined by the least atom $m_*$, although below the threshold the full optimal value may depend on the individual $r_i$.

It is a genuine intersection of the two research programs: the least atom controls whether the sharp homogeneous Poisson-binomial extremizer remains realizable after a biased resampling channel.

The next question is to determine the **exact bias-dependent minimum below this threshold**. That would be a new optimization problem rather than a direct corollary of either paper.

## 4. Strengthening the paper for heterogeneous products

The paper formulates its sharp product inequality for identical coordinate laws $\mu^{\otimes n}$, with a common retention parameter $\rho$. Its proof actually supports a useful heterogeneous version.

Let coordinate $i$ have reference law $\mu_i$, least atom $m_i$, and retention parameter $\rho_i$. Set

$$
\lambda_i=\lambda_*(q,m_i,\rho_i).
$$

For $1<q<2$, we obtain

$$
\boxed{
\log\left\|
\bigotimes_{i=1}^nT_{\rho_i}^{(i)}f
\right\|_q
\le
\mathbb E_{S}\log\|\mathbb E(f\mid X_S)\|_q,
}
$$

where coordinates belong to $S$ independently, with coordinate $i$ included with probability $\lambda_i$.

The vector $(\lambda_1,\ldots,\lambda_n)$ is componentwise sharp: lowering any one coefficient fails for functions depending only on that coordinate.

The proof requires no new analytic inequality. Apply the one-coordinate comparison successively, using the paper's auxiliary-space Hölder argument at each step.

For your Poisson-binomial setting,

$$
\mu_i=\operatorname{Bernoulli}(r_i),\qquad
m_i=\min\{r_i,1-r_i\},
$$

so this gives sharp, nonidentically distributed resampling inequalities for arbitrary Bernoulli product measures.

**The equality classification also transfers.** Every binary coordinate is either nonuniform, covered by the paper's Theorem 5.3 argument, or uniform, covered by its Theorem 8.1. Repeating its coordinate-splitting argument gives product equality cases of the form

$$
f(x_1,\ldots,x_n)=c\prod_{i=1}^n h_i(x_i),
$$

where each $h_i$ is a one-coordinate equality case for its own $(\mu_i,\rho_i)$.

The scalar factors may have different contrasts and different rare outcomes.
