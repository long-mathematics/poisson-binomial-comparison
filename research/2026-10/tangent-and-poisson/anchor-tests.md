# Averaged-anchor obstruction and the Poisson limit

The continuation produced one real theorem, one useful counterexample, and a much cleaner next target.

First, the averaged-anchor inequality we proposed,
$$
\frac1n\sum_iL_i\ge \frac89\,\delta_n(\bar p,\bar q),
$$
is false in sufficiently high dimension. There is an explicit tangent family showing why. Let $n=N+1$,
$$
r=(a,0,\ldots,0),\qquad
w=\left(0,\frac1N,\ldots,\frac1N\right),
$$
and take $p=r+\varepsilon w,\ q=r$. At
$$
a=\frac{N-1}{2N-1},
$$
the averaged-anchor tangent ratio is
$$
\rho_N=
\frac{1-\frac{Na}{N+1}}
{\left(1-\frac{a}{N+1}\right)^N}.
$$
It drops below $8/9$ at $n=11$ and
$$
\rho_N\longrightarrow \frac{\sqrt e}{2}\approx0.82436.
$$
So averaging the anchors loses exactly the information we need. We should discard that target.

The **maximum** anchor, and more particularly a best one-layer anchor certificate, survives.

The useful theorem is the following corrected Hoeffding inequality.

Let $X_i\sim\mathrm{Ber}(r_i)$ independently,
$$
S=\sum_iX_i,\qquad
\mu=\frac1n\sum_i r_i,
$$
and define
$$
A_i^{(k)}=\Pr(S=k,X_i=1).
$$
Then for every $k$,
$$
\boxed{
\Pr(S\ge k+1)
+
\frac12\left(
\max_iA_i^{(k)}-\min_iA_i^{(k)}
\right)
\ge
\Pr(\mathrm{Bin}(n,\mu)\ge k+1).
}
\tag{H}
$$

This has exactly the restricted-averaging proof we were hoping for.

Take $r_i=x=\max r_j$ and $r_j=y=\min r_j$, and let
$$
Z=\sum_{\ell\ne i,j}X_\ell,\qquad
a=\Pr(Z=k-1),\qquad b=\Pr(Z=k).
$$
There are two identities:
$$
A_i^{(k)}-A_j^{(k)}
=
(x-y)a,
\tag{1}
$$
and if
$$
F(r)=\Pr_r(S\ge k+1),
$$
then under the Robin-Hood move
$$
x\mapsto x-\varepsilon,\qquad
y\mapsto y+\varepsilon
$$
we have
$$
F_{\rm new}-F_{\rm old}
=
\varepsilon(x-y-\varepsilon)(a-b).
\tag{2}
$$

Because
$$
A_u^{(k)}-A_v^{(k)}
=
(r_u-r_v)\Pr(S_{-\{u,v\}}=k-1),
$$
the largest $A_i^{(k)}$ occurs at a largest $r_i$, and the smallest at a smallest $r_j$. Hence, as long as we stop at the first level collision,
$$
R:=\max A_i^{(k)}-\min A_i^{(k)}
=(x-y)a,
$$
and
$$
R_{\rm new}-R_{\rm old}=-2\varepsilon a.
$$

Therefore, for
$$
J=F+\frac12R,
$$
$$
J_{\rm new}-J_{\rm old}
=
\varepsilon\left[(x-y-\varepsilon)(a-b)-a\right].
\tag{3}
$$
If $a\ge b$,
$$
(x-y-\varepsilon)(a-b)\le a-b\le a;
$$
if $a<b$, the first term is already negative. Thus
$$
J_{\rm new}\le J_{\rm old}.
$$

Iterate these **max–min moves only until the next level collision**. Eventually $r$ becomes homogeneous, while $J$ never increases. At homogeneity its range term vanishes, giving (H).

This is a very clean instance of our restricted-averaging method. Full pair smoothing was indeed too strong; the “stop at the first collision” rule is essential.

There is also the complementary form. If
$$
B_i^{(k+1)}=\Pr(S=k+1,X_i=0),
$$
then applying (H) to the complemented Bernoullis gives
$$
\boxed{
\Pr(S\ge k+1)
\le
\Pr(\mathrm{Bin}(n,\mu)\ge k+1)
+
\frac12
\left(\max_iB_i^{(k+1)}-\min_iB_i^{(k+1)}\right).
}
\tag{H'}
$$

So heterogeneity can move a tail away from its binomial counterpart only by creating a large **boundary-layer coordinate range**. That is precisely the reserve we wanted.

The next tie-safe certificate is now very natural. Put
$$
D_k=\Pr_p(S\ge k)-\Pr_q(S\ge k),
$$
$$
\Delta_k=\Pr_p(S=k)-\Pr_q(S=k),
$$
and
$$
A_{i,k}
=
\Pr_p(S=k,X_i=1)
-
\Pr_q(S=k,X_i=1).
$$

For a fixed layer $k$, consider the four monotone choices:

$$
\{S\ge k+1\},\qquad
\{S\ge k\},
$$
$$
\{S\ge k+1\}\cup\{S=k,X_i=1\},
$$
and
$$
\{S\ge k+1\}\cup\{S=k,X_i=0\}.
$$

Their best difference is exactly
$$
\boxed{
C_k
=
\max(D_k,D_{k+1})
+
\max_i
\operatorname{dist}
\left(
A_{i,k},
[\min(0,\Delta_k),\max(0,\Delta_k)]
\right).
}
\tag{4}
$$

Consequently
$$
\boxed{T(p,q)\ge \max_k C_k.}
\tag{5}
$$

This is much better behaved than the averaged-anchor quantity:

- it is completely tie-safe;
- it lets the active Hamming layer choose itself;
- it contains the $n=2$ sharp event;
- it also contains the one-boundary tangent events underlying the $R_N(t)$ family;
- low-dimensional numerical optimization drives its ratio toward the known tangent boundary extremizers rather than producing a new interior obstruction.

Importantly, it **does not** falsely eliminate Claude's kink. On the $n=3$, $(\bar p,\bar q)=(0.5,0.3)$ leaf, the certificate itself reaches essentially the same
$$
0.9998227
$$
interior tied point. So we have not smuggled the old gap back in.

This points to what I think is the correct form of the desired theorem:

$$
\boxed{
\max_{0\le k\le n} C_k(p,q)
\ge
\frac89\,
\delta_n(\bar p,\bar q).
}
\tag{T}
$$

If (T) holds, the ordered $8/9$ conjecture follows immediately from (5), with no classification of NP tie strata whatsoever.

And there is an important conceptual simplification: we should no longer seek global radial monotonicity. It is false, as are several stronger smoothing statements. We only need a **barrier principle**:

$$
\boxed{
C<\frac89\delta
\quad\Longrightarrow\quad
\text{an admissible restricted averaging move exists that cannot increase }C.
}
$$

Then repeated level-collision moves reach a canonical configuration with value at least $8/9\delta$, contradicting the assumed sublevel point. The interior kink examples near $1$ simply lie above the barrier and need never be controlled monotonically.

That looks much closer to the right use of our technique.

There is also a second promising development for the other Kontorovich conjecture. Kontorovich's proof of Lemma 4 represents the full binomial as a random mixture over block sizes $M$. Replacing product-TV subadditivity by the sharp
$$
d(P\times R,Q\times S)
\le d_1+d_2-d_1d_2
$$
shows exactly where the conjectural
$$
\delta_N\le\delta_I+\delta_J-\delta_I\delta_J
$$
should enter. His current paper explicitly lists this sharpening and $8/9$ as the two open structural problems.

A naive log-convexity attempt on binomial overlap fails, so Finner alone does not immediately prove it. But the mixture representation confirms that the two Kontorovich problems really are interacting with the same mechanism: **a crude average over branches loses information, while an extreme-aware or hidden-label-aware averaging can retain it**.

I would make (T) the immediate target now. The new lemma (H) gives exactly the tool needed to attack it: any deficit in a count tail must be paid for by a boundary-layer range, and $C_k$ measures the **signed** version of precisely that range rather than bounding the $p$ and $q$ endpoints separately. The remaining task is to show that cancellation of those two range reserves across $p$ and $q$ cannot persist on every layer. That is now a sharply formulated Johnson-layer problem rather than a nonsmooth $2^n$-atom TV problem.
