# Tangent tests and the common-test condition

### 1. The tangent LP is exactly right

For an interior base point $q$ and $w_i\ge0$, put
$$
p=q+\varepsilon w.
$$
With
$$
Y_i=\frac{X_i-q_i}{q_i(1-q_i)},
$$
we have
$$
\frac{dP_{q+\varepsilon w}}{dP_q}
=
1+\varepsilon\sum_iw_iY_i+O(\varepsilon^2),
$$
hence
$$
\boxed{
T'(q;w)
=
\frac12E_q\left|\sum_iw_iY_i\right|.
}
\tag{1}
$$

Normalize
$$
\sum_iw_i=1.
$$
If
$$
\mu=\bar q,
$$
then the infinitesimal homogenized TV is
$$
\boxed{
B_n(\mu)
=
\max_{0\le j\le n-1}
\binom{n-1}{j}\mu^j(1-\mu)^{n-1-j},
}
\tag{2}
$$
with the maximizing $j=\lfloor n\mu\rfloor$ away from the usual mode tie.

Now use
$$
|z|=\max_{|g|\le1}gz.
$$
Then
$$
T'(q;w)
=
\max_{\|g\|_\infty\le1}
\sum_iw_i I_i(g;q),
$$
where
$$
I_i(g;q)
=
\frac12
\left(
E_q[g\mid X_i=1]-E_q[g\mid X_i=0]
\right).
$$

Sion minimax gives the exact identity
$$
\boxed{
\min_{w\in\Delta_n}T'(q;w)
=
\max_{\|g\|_\infty\le1}
\min_i I_i(g;q).
}
\tag{3}
$$

So Claude’s LP formulation is not merely equivalent heuristically; it is the exact dual problem.

Moreover an optimal primal $w$ admits
$$
g(x)=\operatorname{sgn}\left(\sum_iw_iY_i(x)\right)
$$
away from its zero set. Since the score is coordinatewise increasing, this $g$ is a monotone weighted threshold, with fractional values needed only on the zero-score layer.

Thus the tangent conjecture is precisely

$$
\boxed{
\forall q\quad
\exists\,g:\{0,1\}^n\to[-1,1]\text{ monotone such that }
I_i(g;q)\ge\frac89B_n(\bar q)
\quad\forall i.
}
\tag{4}
$$

That is a very clean pivotal-extremizer theorem.

### 2. The one-boundary solution can be done completely analytically

Take
$$
n=N+1,\qquad
q=(0,t,\ldots,t),\qquad Nt<1.
$$
By symmetry write the tangent direction as
$$
w_1=W,\qquad
w_2=\cdots=w_n=v,\qquad
W+Nv=1.
$$

The optimum occurs when
$$
\boxed{
W=\frac{1-Nt}{1-Nt^2},
\qquad
v=\frac{t(1-t)}{1-Nt^2}.
}
\tag{5}
$$

The reason is transparent. Conditional on $X_1=0$, the derivative score is affine in the bulk count $K$; (5) makes the score exactly zero on
$$
K=1.
$$
It is negative at $K=0$, positive for $K\ge2$, and positive whenever $X_1=1$.

The corresponding optimal dual test is therefore

$$
g=
\begin{cases}
-1,&X_1=0,\ K=0,\\
c_N(t),&X_1=0,\ K=1,\\
+1,&X_1=1\text{ or }K\ge2,
\end{cases}
\tag{6}
$$
where equalizing all influences gives
$$
\boxed{
c_N(t)
=
\frac{1-2t+(2-N)t^2}{1-Nt^2}.
}
\tag{7}
$$

For $N=1,t=1/2$,
$$
c_1(1/2)=\frac13,
$$
exactly as Claude found.

And the common pivotal value is
$$
\boxed{
I_1=\cdots=I_n
=
\frac{(1-t)^N}{1-Nt^2}.
}
\tag{8}
$$

Since
$$
\bar q=\frac{Nt}{N+1}
$$
and $Nt<1$, the homogeneous modal probability is
$$
B_n(\bar q)
=
\left(1-\frac{N}{N+1}t\right)^N.
$$
Thus the ratio is exactly
$$
\boxed{
R_N(t)
=
\frac{(1-t)^N}
{(1-Nt^2)
\left(1-\frac{N}{N+1}t\right)^N}.
}
\tag{9}
$$

So the entire $R_N$ family is now derived directly from LP duality rather than guessed from numerics.

Also, (6) is just a mixture of **two of our one-layer tests**:

$$
\{S\ge1\}
$$
and
$$
\{S\ge2\}\cup\{S=1,X_1=1\}.
$$

That is strong evidence that the $C_k$ family is structurally correct.

### 3. We can shrink the tangent target

Let $\mathcal C$ consist of the ordinary Hamming thresholds together with the anchored one-layer up-sets
$$
E_{j,k}^{+}
=
\{S\ge k+1\}\cup\{S=k,X_j=1\},
$$
$$
E_{j,k}^{-}
=
\{S\ge k+1\}\cup\{S=k,X_j=0\}.
$$

Define
$$
\Gamma(q)
=
\max_{\pi\in\operatorname{conv}\mathcal C}
\min_i I_i(\pi;q).
\tag{10}
$$

Numerically, minimizing $\Gamma(q)/B_n(\bar q)$ gives

$$
K_2=0.888888\ldots,\qquad
K_3=0.924952\ldots,\qquad
K_4=0.942039\ldots,
$$
with precisely the same one-boundary minimizers as the **full** $2^n$-variable tangent LP.

So a smaller theorem appears sufficient:

$$
\boxed{
\Gamma(q)\ge\frac89 B_n(\bar q).
}
\tag{11}
$$

This is materially easier-looking than an arbitrary monotone Boolean theorem.

Its minimax dual is especially concrete. For every $w\in\Delta_n$, prove that one event $A\in\mathcal C$ satisfies
$$
\boxed{
\sum_iw_i\,\operatorname{Inf}_i^q(A)
\ge
\frac89B_n(\bar q).
}
\tag{12}
$$

There are explicit formulas. Writing $S_{-i}$ and $S_{-ij}$ for the corresponding Poisson-binomial sums,

$$
J_k
=
\sum_iw_i\Pr(S_{-i}=k-1)
\tag{13}
$$
for the Hamming threshold.

For
$$
E^-_{j,k},
$$
the event actually ignores $X_j$:
$$
E^-_{j,k}=\{S_{-j}\ge k\},
$$
so
$$
\boxed{
J^-_{j,k}
=
\sum_{i\ne j}
w_i\Pr(S_{-ij}=k-1).
}
\tag{14}
$$

And
$$
\boxed{
\begin{aligned}
J^+_{j,k}
={}&
w_j\big[
\Pr(S_{-j}=k-1)+\Pr(S_{-j}=k)
\big]\\
&+
\sum_{i\ne j}w_i
\big[
q_j\Pr(S_{-ij}=k-2)
+
(1-q_j)\Pr(S_{-ij}=k)
\big].
\end{aligned}
}
\tag{15}
$$

Thus (11) has become a deterministic inequality about Poisson-binomial point probabilities:

$$
\boxed{
\max_{k,j}
\{J_k,J^-_{j,k},J^+_{j,k}\}
\ge\frac89B_n(\bar q).
}
\tag{16}
$$

That is the target I would attack first.

### 4. The Russo–Margulis global step is correct—but stronger than the tangent theorem

Let
$$
d_i=p_i-q_i,\qquad
r_t=q+td,\qquad
D=\sum_i d_i.
$$
For every fixed $g$,
$$
\boxed{
\frac12(E_pg-E_qg)
=
\int_0^1
\sum_i d_i I_i(g;r_t)\,dt.
}
\tag{17}
$$

If $k_*$ is the fixed NP threshold for the endpoint binomials
$$
\Bin(n,\bar p),\qquad \Bin(n,\bar q),
$$
then
$$
\boxed{
\delta_n(\bar p,\bar q)
=
D\int_0^1
\Pr\!\big(
\Bin(n-1,\bar r_t)=k_*-1
\big)\,dt.
}
\tag{18}
$$

So it is sufficient to find **one** $g$ satisfying
$$
\boxed{
\sum_i d_i I_i(g;r_t)
\ge
\frac89D\,
\Pr(
\Bin(n-1,\bar r_t)=k_*-1)
\quad
\forall t.
}
\tag{19}
$$

Then integrate.

One important warning: the tangent optimizer at $t=0$ cannot simply be reused. I found very easy examples where it deteriorates badly.

For instance, in $n=3$,
$$
q\approx(0.749293,0.119144,0.643980),
$$
$$
p\approx(0.954965,0.746455,0.789922).
$$
A $g$ optimal for the tangent LP at $q$ has weighted influence ratio above $2$ initially, but falls to about
$$
0.3695
$$
near $t=1$.

So step 3 is genuinely new; it does not follow by continuity from the tangent theorem.

On the other hand, when I solve the **simultaneous** LP for one $g$ over a dense grid of the entire segment, I find no failure through the tested dimensions. More strikingly, restricting $g$ to the convex hull of the one-layer $C_k$ events also survived boundary-heavy tests through $n=6$.

In the explicit $n=3$ example above, the common global test is actually much simpler than the tangent optimizer: one leave-one-coordinate-out threshold works over the whole segment with substantial slack.

So the global statement remains quite plausible.

### 5. The exact next two lemmas

I would now split the proof attempt cleanly:

1. **Tangent one-layer lemma**
   $$
   \max_{A\in\mathcal C}
   \sum_iw_i\operatorname{Inf}_i^q(A)
   \ge
   \frac89B_n(\bar q)
   \qquad
   \forall q,\ w\in\Delta_n.
   \tag{L}
   $$

   This proves the infinitesimal $8/9$ theorem and should also classify equality. The one-boundary calculation above supplies the exact sharp model.

2. **Common-test foliation lemma**
   For every ordered $p\ge q$, there is a convex combination $g\in\operatorname{conv}\mathcal C$ such that (19) holds for all $t\in[0,1]$.

   This immediately integrates to the full ordered $8/9$ inequality.

I also checked one tempting shortcut and it fails: demanding coefficientwise positivity after expanding (19) in the Bernstein basis is too strong; there are already $n=3,4$ examples where those coefficients fail even though the polynomial inequality has a feasible common test. So the global proof has to exploit actual polynomial positivity/crossing structure, not termwise positivity.

This feels substantially cleaner than the earlier smoothing program. The nonsmooth tie strata have disappeared entirely. Restricted averaging is still present, but now in the tangent pivotal game where it belongs, and the foliation appears only through the exact Russo–Margulis identity. The next concrete attack should be (L), using the explicit formulas (13)–(15).
