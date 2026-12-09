# Finite-gap inequalities and the sampling counterexample

## 1. Hellinger affinity settles the large-signal regime

For Bernoulli parameters define the affinity
$$
\rho(u,v)
=
\sqrt{uv}+\sqrt{(1-u)(1-v)}.
$$
Let
$$
a=\bar p,\qquad b=\bar q,
\qquad
\rho_i=\rho(p_i,q_i).
$$

The product affinity is
$$
\rho(P_p,P_q)=\prod_{i=1}^n\rho_i.
$$
Joint concavity of the Bernoulli affinity, followed by AM–GM, gives
$$
\prod_{i=1}^n\rho_i
\le
\left(\frac1n\sum_i\rho_i\right)^n
\le
\rho(a,b)^n.
$$

Since
$$
\TV(P,Q)\ge 1-\rho(P,Q),
$$
we obtain the completely mean-dependent lower bound
$$
\boxed{
V_n(p,q)\ge 1-\rho(a,b)^n.
}
\tag{1}
$$

On the other hand, Fuchs–van de Graaf gives
$$
H_n(a,b)
\le
\sqrt{1-\rho(a,b)^{2n}}.
$$
Writing
$$
s=\rho(a,b)^n,
$$
we therefore have
$$
\frac{V_n(p,q)}{H_n(a,b)}
\ge
\frac{1-s}{\sqrt{1-s^2}}
=
\sqrt{\frac{1-s}{1+s}}.
$$
This is at least $8/9$ whenever
$$
\frac{1-s}{1+s}\ge\frac{64}{81},
$$
or equivalently
$$
\boxed{
\rho(a,b)^n\le\frac{17}{145}.
}
\tag{2}
$$

Thus the conjecture is already proved throughout the explicit region (2). This does not help near the diagonal, where Hellinger distance is quadratic while TV is linear, but it removes the genuinely large-separation regime without any tie analysis.

This can be combined directly with the fixed-total-gap theorem: use whichever of
$$
1-\rho(a,b)^n
\quad\text{and}\quad
B_n(\Delta)
$$
is larger.

---

## 2. Maclaurin gives a rigorous finite-gap-to-tangent bridge

Set
$$
r_i=\frac{p_i+q_i}{2},
\qquad
g_i=p_i-q_i\ge0,
\qquad
\Delta=\sum_i g_i.
$$

At coordinate $i$, write
$$
P_i=M_i+D_i,\qquad Q_i=M_i-D_i,
$$
where $M_i=\operatorname{Ber}(r_i)$ and $D_i$ is a signed measure satisfying
$$
\|D_i\|_1=g_i.
$$

Expanding the products,
$$
\frac{P_p-P_q}{2}
=
\sum_{\substack{S\subseteq[n]\\|S|\ {\rm odd}}}
\bigotimes_{i\in S}D_i
\otimes
\bigotimes_{j\notin S}M_j.
$$
Let $U$ be the first-chaos part, consisting of $|S|=1$. Then
$$
V_n(p,q)
\ge
\|U\|_1
-
\sum_{\substack{|S|\ge3\\|S|\ {\rm odd}}}
\prod_{i\in S}g_i.
\tag{3}
$$

Maclaurin’s inequalities give
$$
e_k(g_1,\ldots,g_n)
\le
\binom nk\left(\frac{\Delta}{n}\right)^k.
$$
Consequently the entire higher odd-chaos remainder is bounded by
$$
\boxed{
\mathcal R_n(\Delta)
=
\frac{(1+\Delta/n)^n-(1-\Delta/n)^n}{2}
-\Delta.
}
\tag{4}
$$
In particular,
$$
\mathcal R_n(\Delta)=O(\Delta^3),
$$
uniformly for fixed $n$.

For the homogeneous denominator, with midpoint
$$
\bar r=\frac{a+b}{2},
$$
the same expansion gives
$$
H_n(a,b)
\le
\Delta\,M_{n-1}(\bar r)+\mathcal R_n(\Delta),
\tag{5}
$$
where
$$
M_{n-1}(u)
=
\max_k\Pr(\operatorname{Bin}(n-1,u)=k).
$$

Suppose a tangent estimate supplies a strict margin
$$
\|U\|_1
\ge
\left(\frac89+\eta\right)
\Delta M_{n-1}(\bar r).
$$
Then (3)–(5) imply the full finite-gap inequality whenever
$$
\boxed{
\mathcal R_n(\Delta)
\le
\frac{9\eta}{17}\,
\Delta M_{n-1}(\bar r).
}
\tag{6}
$$

This is a useful repair of the tangent-to-finite argument. It does not assume radial monotonicity, which can fail; it pays explicitly for every higher odd chaos.

Thus the global problem can be covered by three overlapping mechanisms:

$$
\begin{array}{c}
\text{large signal: Hellinger,}\\
\text{moderate gap: fixed-gap theorem,}\\
\text{small gap: tangent margin plus (6).}
\end{array}
$$

Our exact $n=2$ theorem, the full $n=3$ $9/10$ theorem, and the tangent results in dimensions $4,5,6$ already populate the low-dimensional part of this scheme.

---

## 3. Hoeffding’s sampling comparison gives a beautiful reformulation—but the naive $9/8$ bound is false

Regard coordinate $i$ as a binary experiment
$$
W_i=(P_i,Q_i),
\qquad
P_i=\operatorname{Ber}(p_i),\quad
Q_i=\operatorname{Ber}(q_i).
$$

Choose labels
$$
I_1,\ldots,I_n\stackrel{\rm iid}{\sim}\operatorname{Unif}[n]
$$
and reveal the labels together with the observations. Conditional on the occupancy counts
$$
C_i=\#\{j:I_j=i\},
$$
the experiment is
$$
\bigotimes_i W_i^{\otimes C_i}.
$$
Let
$$
V_{\rm lab}
=
\mathbb E_C
\TV\!\left(
\bigotimes_iP_i^{\otimes C_i},
\bigotimes_iQ_i^{\otimes C_i}
\right).
$$

If the labels are hidden, each observation has law
$$
\operatorname{Ber}(\bar p)
\quad\text{or}\quad
\operatorname{Ber}(\bar q),
$$
so data processing gives
$$
\boxed{
H_n(\bar p,\bar q)\le V_{\rm lab}.
}
\tag{7}
$$

This made the following reverse de-Poissonization inequality tempting:
$$
V_{\rm lab}\stackrel{?}{\le}\frac98V_n(p,q).
\tag{8}
$$

But (8) is false, with asymptotic ratio $3/2$.

Take $n=2$ and
$$
p=(1,\varepsilon),\qquad
q=(1-\varepsilon,0).
$$
Then
$$
V_2(p,q)=\varepsilon.
$$
The homogenized pair has
$$
\bar p=\frac{1+\varepsilon}{2},
\qquad
\bar q=\frac{1-\varepsilon}{2},
$$
and in fact
$$
H_2(\bar p,\bar q)=\varepsilon.
$$

For the labelled occupancy experiment:

- two copies of coordinate $1$ have TV $2\varepsilon-\varepsilon^2$;
- two copies of coordinate $2$ have the same TV;
- one of each has TV $\varepsilon$.

Hence
$$
V_{\rm lab}
=
\frac14(2\varepsilon-\varepsilon^2)
+\frac12\varepsilon
+\frac14(2\varepsilon-\varepsilon^2)
=
\frac32\varepsilon-\frac12\varepsilon^2.
$$
Therefore
$$
\frac{V_{\rm lab}}{V_2(p,q)}
\longrightarrow\frac32.
$$

So Hoeffding’s with-replacement comparison cannot by itself prove $8/9$. The example is nevertheless very informative:

$$
\frac{V_{\rm lab}}{V_{\rm source}}\to\frac32,
\qquad
\frac{H_2}{V_{\rm lab}}\to\frac23,
\qquad
\frac{H_2}{V_{\rm source}}=1.
$$

The excessive information created by label collisions is precisely destroyed when the labels are hidden.

---

## 4. The correct repair is a two-state Bellman reserve

Let $Z\in[-1,1]$ be the posterior bias in the labelled occupancy experiment:
$$
Z
=
\frac{P_{\rm lab}-Q_{\rm lab}}
     {P_{\rm lab}+Q_{\rm lab}}.
$$
The expectation is taken under the equal-prior mixture
$$
M_{\rm lab}=\frac{P_{\rm lab}+Q_{\rm lab}}2.
$$
Then
$$
V_{\rm lab}=E|Z|.
$$

Let $X$ denote only the unlabelled observations, and put
$$
m(X)=E[Z\mid X].
$$
The tower property for posterior means gives
$$
H_n(\bar p,\bar q)=E|m(X)|.
$$

Now introduce the conditional quadratic information
$$
K(X)=E[Z^2\mid X].
$$
Since $|z|\ge z^2$ for $|z|\le1$,
$$
E(|Z|\mid X)-|m(X)|
\ge
K(X)-|m(X)|.
$$
The left side is nonnegative, so
$$
\boxed{
V_{\rm lab}-H_n(\bar p,\bar q)
\ge
E\bigl(K(X)-|m(X)|\bigr)_+.
}
\tag{9}
$$

This is the exact kind of “mean plus information” reserve that appeared in our two-state Bellman work. It is also a particularly simple bounded-moment inequality; the more general sharp support-sensitive version in our handoff was designed for exactly this kind of conditional cancellation.

Consequently, the following inequality would settle the conjecture:

$$
\boxed{
V_{\rm lab}-\frac98V_n(p,q)
\le
E\bigl(K(X)-|m(X)|\bigr)_+.
}
\tag{BR}
$$

Indeed, (9) and (BR) give
$$
H_n
\le
V_{\rm lab}
-
E(K-|m|)_+
\le
\frac98V_n.
$$

This is materially better than the false occupancy inequality:

- In the sharp $8/9$ family, label hiding loses essentially nothing, and the labelled amplification itself approaches $9/8$.
- In the opposite-boundary $3/2$ example, the labelled amplification is larger, but conditional label cancellation supplies the missing reserve.
- Ties cause no differentiability problem: everything is written using posterior means, absolute values, and conditional moments.

The quantity
$$
E Z^2
=
\frac12\sum_x
\frac{(P(x)-Q(x))^2}{P(x)+Q(x)}
$$
is the normalized triangular discrimination, also called the Vincze–Le Cam divergence. Thus the candidate proof tracks exactly two information states:

$$
\boxed{\text{total variation }E|Z|
\quad\text{and}\quad
\text{quadratic information }EZ^2.}
$$

This is a much better fit for our Family-119-style Bellman machinery than Finner alone.

---
