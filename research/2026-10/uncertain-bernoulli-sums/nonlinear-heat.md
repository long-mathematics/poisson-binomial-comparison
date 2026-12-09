# October proof notes on the sublinear central limit theorem

## 1. A log-free Berry–Esseen theorem for smooth test functions

Song proves, for bounded Lipschitz $\phi$,

$$
\left|\widehat{\mathbb E}\phi(W_n)-\mathcal N_G[\phi]\right|
\leq
\frac{\operatorname{Lip}(\phi)}{\sqrt n}
\left(
\frac{16\beta m_3}{\pi\alpha^2}\log n
+2\sqrt\beta
\right).
$$

Here $\alpha,\beta$ are the lower and upper variances, $m_3$ is the upper third absolute moment, and $W_n=n^{-1/2}\sum_iX_i$.

I can strengthen this as follows.

**Theorem A — Log-free smooth-test estimate.**

Under Song's probabilistic hypotheses, suppose additionally that $\phi\in C_b^2(\mathbb R)$ and that $\phi''$ is Lipschitz. Then

$$
\boxed{
\left|\widehat{\mathbb E}\phi(W_n)-\mathcal N_G[\phi]\right|
\leq
\left(\frac{\beta}{6\alpha}+\frac13\right)
\frac{m_3}{\sqrt n}\,
\operatorname{Lip}(\phi'').
}
\tag{A}
$$

Thus the convergence rate becomes

$$
\boxed{O(n^{-1/2})}
$$

without a logarithmic factor.

Unlike a generic smoothing argument, this retains an explicit constant depending only on the two variance bounds.

The essential additional observation is that for sufficiently smooth initial data, the nonlinear heat evolution preserves a quantitative Lipschitz bound on its second derivative:

$$
\boxed{
\operatorname{Lip}(u_{xx}(t,\cdot))
\leq
\frac{\beta}{\alpha}\operatorname{Lip}(\phi''),
\qquad t\geq0.
}
\tag{B}
$$

Song's estimate for arbitrary Lipschitz data is instead proportional to $1/t$.

This distinction eliminates the singular integral responsible for his $\log n$ term.

## 2. Improved constants for Song's original Lipschitz theorem

We can also strengthen the original estimate **without adding any smoothness assumption**.

Write

$$
H_{n-1}=\sum_{j=1}^{n-1}\frac1j,\qquad H_0=0.
$$

**Theorem B — Refined endpoint Berry–Esseen bound.**

Under exactly the assumptions of Song's Theorem 1.1,

$$
\boxed{
\begin{aligned}
&\left|\widehat{\mathbb E}\phi(W_n)-\mathcal N_G[\phi]\right|\\
&\quad\leq
\frac{\operatorname{Lip}(\phi)}{\sqrt n}
\left[
\frac{4\beta(m_3+2\alpha\sqrt\beta)}
{3\pi\alpha^2}\,H_{n-1}
+2\sqrt\beta
\right].
\end{aligned}
}
\tag{C}
$$

This still has order $(1+\log n)/\sqrt n$, but improves the coefficient of the logarithmic term.

Indeed, since

$$
m_3\geq\beta^{3/2},\qquad \alpha\leq\beta,
$$

the new harmonic-term coefficient is at most **one quarter** of Song's logarithmic coefficient.

The improved estimate follows directly from Song's two regularity bounds,

$$
[u_{xx}(t)]_{\mathrm{Lip}}
\leq\frac{8\beta L}{\pi\alpha^2t}
$$

and

$$
|u_t(t+h,x)-u_t(t,x)|
\leq
\frac{4\beta^{3/2}L}{\pi\alpha t}\sqrt h,
$$

where $L=\operatorname{Lip}(\phi)$.

Instead of using the nonlinear Stein interpolation at every step, we use a second-order Taylor expansion in space and an integral remainder in time. This separates the third-moment contribution from the temporal regularity contribution and saves constants.

These are derived bounds, not claims that their constants are optimal or that no equivalent estimates exist elsewhere in the literature.

## 3. Extension to independent, non-identically distributed variables

This is the broader probabilistic generalization.

**Theorem C — Non-identically distributed sublinear Berry–Esseen bound.**

Let $X_1,\ldots,X_n$ be independent in Peng's directional sense, with their one-step laws admitting the compact representations used by Song.

Assume

$$
\widehat{\mathbb E}[X_i]
=\widehat{\mathbb E}[-X_i]=0,
$$

and that positive numbers $c_i$ satisfy

$$
-\widehat{\mathbb E}[-X_i^2]=\alpha c_i,
\qquad
\widehat{\mathbb E}[X_i^2]=\beta c_i,
$$

with $0<\alpha\leq\beta$. Put

$$
m_i=\widehat{\mathbb E}|X_i|^3,\qquad
V=\sum_{i=1}^n c_i,\qquad
R_i=\sum_{j=i+1}^n c_j.
$$

Then, for $W=V^{-1/2}\sum_iX_i$, the following hold.

**For every bounded Lipschitz function $\phi$:**

$$
\boxed{
\begin{aligned}
&\left|\widehat{\mathbb E}\phi(W)-\mathcal N_G[\phi]\right|\\
&\leq\frac{\operatorname{Lip}(\phi)}{\sqrt V}
\left[
\sum_{i=1}^{n-1}
\frac{
\displaystyle\frac{4\beta m_i}{3\pi\alpha^2}
+\displaystyle\frac{8\beta^{3/2}c_i^{3/2}}{3\pi\alpha}
}{R_i}
+2\sqrt{\beta c_n}
\right].
\end{aligned}
}
\tag{D}
$$

**For bounded $C^2$ functions with Lipschitz second derivative:**

$$
\boxed{
\begin{aligned}
&\left|\widehat{\mathbb E}\phi(W)-\mathcal N_G[\phi]\right|\\
&\leq
\frac{\operatorname{Lip}(\phi'')}{V^{3/2}}
\left[
\frac{\beta}{6\alpha}\sum_{i=1}^n m_i
+\frac{\beta^{3/2}}3\sum_{i=1}^n c_i^{3/2}
\right].
\end{aligned}
}
\tag{E}
$$

Since $m_i\geq(\beta c_i)^{3/2}$, (E) implies

$$
\left|\widehat{\mathbb E}\phi(W)-\mathcal N_G[\phi]\right|
\leq
\left(\frac{\beta}{6\alpha}+\frac13\right)
\frac{\sum_i m_i}{V^{3/2}}
\operatorname{Lip}(\phi'').
$$

This establishes a Lyapunov-type estimate without requiring identical one-step distributions.

Taking $c_i=1$ and $m_i=m_3$ recovers Theorems A and B.

## 4. Proof of the extensions

Here is the central argument, including the regularity step on which Theorem A depends.

### Step 1. Strengthen the nonlinear heat-equation regularity

Start with smooth approximations of $G$ and $\phi$, as in Song's Section 2.

Write

$$
w=u_t=G(u_{xx}).
$$

Because $G$ is strictly increasing, the smoothed equation gives

$$
w_t=A(w)w_{xx},
\qquad
\frac{\alpha}{2}\leq A(w)\leq\frac{\beta}{2}.
$$

Differentiating in space, $z=w_x$ satisfies

$$
z_t=A(w)z_{xx}+A'(w)z z_x.
$$

There is no zeroth-order term. The parabolic maximum principle therefore yields

$$
\|z(t)\|_\infty\leq\|z(0)\|_\infty.
$$

If $M=\operatorname{Lip}(\phi'')$, then

$$
\|w_x(0)\|_\infty
=\|(G(\phi''))_x\|_\infty
\leq\frac{\beta}{2}M.
$$

Consequently,

$$
\operatorname{Lip}(u_{xx}(t))
\leq\frac{2}{\alpha}\|w_x(t)\|_\infty
\leq\frac{\beta}{\alpha}M.
$$

The bounds are uniform under the smooth approximation, so they pass to the limiting solution.

This proves (B).

Song's linear smoothing lemma also gives

$$
|w(t+h,x)-w(t,x)|
\leq\frac{\beta^{3/2}}2M\sqrt h.
\tag{1}
$$

### Step 2. A direct one-step replacement estimate

Let $h_i=c_i/V$, $\tau_i=R_i/V$, and consider

$$
\mathcal T_i u(\tau,x)
=
\widehat{\mathbb E}\left[
u\left(\tau,x+\frac{X_i}{\sqrt V}\right)
\right].
$$

A second-order Taylor expansion gives

$$
u(\tau,x+y)
=
u(\tau,x)+yu_x(\tau,x)
+\frac{y^2}{2}u_{xx}(\tau,x)+\mathcal R,
$$

where

$$
|\mathcal R|
\leq\frac16\operatorname{Lip}(u_{xx}(\tau))|y|^3.
$$

The zero-mean and variance assumptions give the exact second-order matching identity

$$
\widehat{\mathbb E}\left[
\frac{X_i}{\sqrt V}u_x
+\frac{X_i^2}{2V}u_{xx}
\right]
=
h_iG(u_{xx}).
$$

Thus

$$
\left|
\mathcal T_i u(\tau,x)
-u(\tau,x)-h_i u_t(\tau,x)
\right|
\leq
\frac{m_i}{6V^{3/2}}
\operatorname{Lip}(u_{xx}(\tau)).
\tag{2}
$$

For the time increment,

$$
u(\tau+h_i,x)-u(\tau,x)
=\int_0^{h_i}w(\tau+s,x)\,ds.
$$

Under the smooth-test assumption, (1) gives

$$
\left|
u(\tau+h_i,x)-u(\tau,x)-h_i w(\tau,x)
\right|
\leq\frac{\beta^{3/2}}3 M h_i^{3/2}.
\tag{3}
$$

Combining (2), (3), and (B),

$$
\left|
\mathcal T_i u(\tau_i,x)
-u(\tau_i+h_i,x)
\right|
\leq
\frac{M}{V^{3/2}}
\left[
\frac{\beta m_i}{6\alpha}
+\frac{\beta^{3/2}c_i^{3/2}}3
\right].
$$

Telescoping over all $i$ proves (E), including the final step.

### Step 3. Recover the improved Lipschitz estimate

For general bounded Lipschitz $\phi$, Song supplies

$$
\operatorname{Lip}(u_{xx}(\tau))
\leq\frac{8\beta L}{\pi\alpha^2\tau}
$$

and

$$
|w(\tau+s,x)-w(\tau,x)|
\leq\frac{4\beta^{3/2}L}{\pi\alpha\tau}\sqrt s.
$$

Substitution into (2) and the time integral yields, for $i<n$,

$$
\left|
\mathcal T_i u(\tau_i,x)
-u(\tau_i+h_i,x)
\right|
\leq
\frac{L}{\sqrt V R_i}
\left[
\frac{4\beta m_i}{3\pi\alpha^2}
+\frac{8\beta^{3/2}c_i^{3/2}}{3\pi\alpha}
\right].
$$

For $i=n$, the initial time is reached. We use the direct Lipschitz estimate

$$
\left|
\mathcal T_n\phi(x)-P^G_{h_n}\phi(x)
\right|
\leq
2L\sqrt{\frac{\beta c_n}{V}}.
$$

Telescoping proves (D), and hence Theorem B.

The argument uses Song's established parabolic estimates, but avoids the nonlinear Stein interpolation in obtaining the stated constants.

## 5. Application to uncertain Bernoulli sums

This provides a concrete connection with our Poisson–binomial research.

Suppose an adversary selects $p_i\in[\delta,1-\delta]$, potentially depending on previous outcomes, where $0<\delta\leq1/2$. Let

$$
X_i=B_i-p_i,\qquad
B_i\mid p_i\sim\operatorname{Bernoulli}(p_i).
$$

For the associated rectangular sublinear expectation, the one-step variance and moment bounds are

$$
\alpha=\delta(1-\delta),\qquad
\beta=\frac14,\qquad m_3=\frac18.
$$

Theorem B therefore gives

$$
\boxed{
\left|
\sup_{\pi}\mathbb E_\pi\phi(W_n)
-\mathcal N_G[\phi]
\right|
\leq
\frac{\operatorname{Lip}(\phi)}{\sqrt n}
\left[
\frac{\alpha+1/8}{3\pi\alpha^2}H_{n-1}
+1
\right].
}
$$

Here $\pi$ denotes an admissible adaptive strategy, and $W_n$ is the normalized centered sum.

This is an explicit quantitative theorem for adaptively biased Bernoulli sums.

It is distinct from our exact finite-dimensional comparison theorem, but it provides an asymptotic theory for a larger class of processes in which the Bernoulli parameters are not fixed.

## 6. A further extension: approximate variance matching

The same smooth-test argument tolerates nonproportional variance intervals.

Suppose the actual lower and upper variances are $\alpha_i,\beta_i$, and define

$$
d_i=\max\{
|\alpha_i-\alpha c_i|,
|\beta_i-\beta c_i|
\}.
$$

Assuming zero means, an additional error term suffices:

$$
\boxed{
\frac{\|\phi''\|_\infty}{2V}\sum_i d_i.
}
$$

Thus the right side of (E), plus this quantity, bounds the discrepancy from the reference $G$\-normal law.

This gives a perturbative triangular-array theorem even when the variance intervals are not exactly proportional, provided their aggregate discrepancy is controlled.
