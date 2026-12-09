# XS-right from a quadratic activity bound

**Date:** 10 November 2026.  
**Status:** New analytic working proof, with exact-arithmetic and high-precision diagnostics. Independent mathematical review remains appropriate.  
**Inputs for the final singleton conclusion:** Theorem L (XS-left) in `kontorovich_handoff_addendum_2026-11-10.md`, and the maximum-principle, endpoint, target-tie, and matching-rank reductions in `kontorovich_homogenization_research_handoff_2026-10-10.md`.

## Result and scope

This note proves XS-right on every active unmatched configuration. Its two new ingredients are:

1. The stronger activity bound
   \[
   a\le \left(\frac{x}{d}\right)^2,
   \]
   replacing the previous linear bound \(a\le x/d\).
2. A **tie-free quadratic-cone theorem**: XS-right holds for arbitrary \(x,y\) whenever \(a\le(x/d)^2\). No source tie or target activity is needed for this theorem.

Combining XS-right with Theorem L gives both halves of XS and therefore CURV. The previously established singleton reductions then give singleton SK. This note does **not** prove unrestricted two-block SK or H89.

A logical correction to the November addendum: XS is a sufficient strengthening of CURV, not an established equivalent formulation. Knowing XS-left does not make XS-right necessary for CURV. This proof establishes the stronger XS-right statement directly, so that distinction causes no remaining gap in this route.

## 1. Notation

Let \(k,d\ge1\) be integers, \(n=k+d\), \(N=n+1\), and \(1\le R\le k\). Write \(j=k-R\). For \(-k<z<d\) and \(0\le c\le1\), define

\[
F_{c,j}(z)=
\frac{(k+z+c)^{k-j-1}(d+1-z-c)^{d+j+1}}
     {(k+z)^{k-1}(d-z)^{d-1}}.
\]

When \(j\) is fixed, write \(F_c=F_{c,j}\). Also set

\[
\ell_R(W)=R\log W+(N-R)\log(N-W).
\]

A source tie is

\[
(k+x)^k(d-x)^d=(k-y)^k(d+y)^d,
\qquad 0<x<d,\quad0<y<k.
\]

Write \(w=k+x\), \(v=k-y\), \(\delta=d-x\), and \(e=d+y\). The target endpoints are \(u=w+a\), \(v_b=v+b\), where \(0\le b\le a\le1\).

The right cross-support inequality is

\[
\boxed{F_a(x)-F_b(-y)\le(x+y)F_a'(x).}\tag{XS-R}
\]

## 2. A harmonic bound on source conjugates

### Lemma 1

Every source tie satisfies

\[
\boxed{y\le\frac{dx}{d-x}.}\tag{HB}
\]

This lemma is valid for all real \(k,d>0\).

### Proof

Put \(s=x/d\) and \(y_0=ds/(1-s)\). If \(y_0\ge k\), the claim follows from \(y<k\). Otherwise \(y_0\ge x\) and \(x<k\). For \(Y\in[x,k)\),

\[
k\log\frac{k+x}{k-Y}\ge x+Y.
\]

Indeed, the difference has derivative \(Y/(k-Y)\ge0\) in \(Y\); at \(Y=x\), it is nonnegative by
\(\log((1+r)/(1-r))\ge2r\).

Consequently,

\[
\begin{aligned}
&\log\frac{(k+x)^k(d-x)^d}{(k-y_0)^k(d+y_0)^d}\\
&\qquad\ge d\left[s+\frac{s}{1-s}+2\log(1-s)\right]\ge0.
\end{aligned}
\]

The expression in brackets vanishes at zero and has derivative \(s^2/(1-s)^2\). The source kernel at \(k-Y\) strictly decreases as \(Y\) increases. Hence its conjugate \(y\) is at most \(y_0\). ∎

## 3. The quadratic activity bound

### Theorem 2

At a source tie, if the target likelihood crossing is at most \(k\), then

\[
\boxed{a\le\left(\frac{x}{d}\right)^2.}\tag{QB}
\]

In particular, this holds whenever a target rank \(R\le k\) is active. Only the upper activity constraint is used.

### Proof

First compare \(v=k-y\) with the quadratic-shifted upper endpoint

\[
u_*(x)=k+x+\left(\frac{x}{d}\right)^2.
\]

As \(x\) varies, let \(y=y(x)\) be its source conjugate. Differentiating the source tie gives

\[
y'(x)=\frac{xve}{yw\delta}.
\]

Set

\[
T(x)=\ell_k(u_*(x))-\ell_k(v(x)).
\]

Let \(s=x/d\). Then

\[
u_*=w+s^2,\qquad N-u_*=(1-s)(d+1+s),
\]

and direct differentiation gives

\[
T'(x)=\frac{Nx}{w\delta}
\left[
\frac{e}{e+1}-
\frac{w(d+s)(d+2s)}{d(w+s^2)(d+1+s)}
\right].\tag{1}
\]

The harmonic bound yields \(e\le d/(1-s)\), so

\[
\frac{e}{e+1}\le\frac{d}{d+1-s}.
\]

On the other hand, \(w\ge ds\) implies

\[
\frac{w}{w+s^2}\ge\frac{d}{d+s}.
\]

Therefore the second term in brackets in (1) is at least

\[
\frac{d+2s}{d+1+s}\ge\frac{d}{d+1-s},
\]

where the last inequality reduces to \(2s(1-s)\ge0\). Thus \(T'(x)\le0\). Since \(T(0)=0\) in the limiting sense,

\[
\ell_k(u_*)\le\ell_k(v).\tag{2}
\]

The target upper activity constraint gives

\[
\ell_k(w+a)\ge\ell_k(v+b)\ge\ell_k(v).
\]

For the second inequality, activity implies \(v+b<k\), and \(\ell_k\) is increasing below \(k\). Since \(w+a>k\), and \(\ell_k\) decreases above \(k\), (2) forces \(w+a\le u_*\). This is (QB). ∎

### Remarks

The quadratic bound is strictly stronger than \(a\le x/d\) in the interior. By reflection, the corresponding bound for upper unmatched ranks is

\[
1-b\le\left(\frac{y}{k}\right)^2.
\]

The coefficient 1 in a uniform bound \(a\le C(x/d)^2\) cannot be decreased: on the \(b=0\), rank-\(k\) target-tie boundary, as \(x\to d\), the conjugate target endpoint approaches \(N\), so \(a\to1\) and \((x/d)^2\to1\).

## 4. Convexity and the diagonal anchor

### Lemma 3

For the integer parameters above, every \(F_{c,j}\) is convex on \((-k,d)\). Moreover,

\[
F_{a,j}(0)\le F_{0,j}(0).\tag{3}
\]

### Proof

Expand both numerator factors in nonnegative powers of \(c\) and \(1-c\). The resulting terms are positive multiples of

\[
(k+z)^{-\alpha}(d-z)^\beta,
\quad \alpha\ge0,\quad\beta\in\mathbb Z.
\]

For \(\beta\le0\), these terms are log-convex. For \(\beta\ge1\), they are products of positive, decreasing, convex functions of \(z\), and hence convex. Thus their sum is convex.

At \(z=0\), the logarithmic derivative in \(a\) of the numerator is

\[
\frac{R-1}{k+a}-\frac{N-R}{d+1-a}<0,
\]

which proves (3). ∎

The central new supporting-line estimate is

\[
\boxed{
F_{a,j}'(x)\ge F_{0,j}'(0)
\quad\text{if}\quad a\le(x/d)^2.
}\tag{4}
\]

Its proof is given next.

## 5. The slope estimate at the quadratic boundary

Let \(G_a=F_{a,0}\) and \(G_*=G_0(0)\). For \(a=s^2\in(0,1)\), put \(x_0=ds\). Convexity will extend any derivative estimate at \(x_0\) to every \(x\ge x_0\).

At this boundary, write

\[
w=k+ds,\quad u=w+s^2,\quad r=(1-s)(d+1+s),
\]

\[
C=\left(1+\frac{s^2}{w}\right)^{k-1},
\qquad B=1+\frac{s}{d+1}.
\]

Then

\[
V:=\frac{G_a(x_0)}{G_*}=C(1-s)^2B^{d+1},\tag{5}
\]

and

\[
-\frac{dG_a'(x_0)}{G_*}
=C(1-s)B^{d+1}(A_0+\beta),\tag{6}
\]

where

\[
A_0=1-\frac{ds}{d+1+s}\ge1-s,
\qquad
\beta=\frac{d(1-s)(k-1)s^2}{uw}.
\]

### Adjacent rank: \(j=0\)

Set \(\theta=(k-1)/w\in[0,1)\). Then

\[
\log C\le\theta s^2,
\qquad
w=\frac{1+ds}{1-\theta},
\qquad
\frac{\beta}{A_0}\le s\theta(1-\theta).
\]

It follows that

\[
C(A_0+\beta)
\le A_0\exp\!\left(s\theta(1+s-\theta)\right)
\le A_0\exp\!\left(\frac{s(1+s)^2}{4}\right).\tag{7}
\]

Also, writing \(z=s/(d+1)\),

\[
B^{d+1}A_0=(1+z)^d[1-(d-1)z]\le1+z\le1+s/2.\tag{8}
\]

The first inequality in (8) follows from convexity of \((1+z)^{-(d-1)}\), which gives
\((1+z)^{-(d-1)}\ge1-(d-1)z\).

Combining (6)–(8),

\[
0<-\frac{dG_a'(x_0)}{G_*}
\le(1-s)(1+s/2)\exp\!\left(\frac{s(1+s)^2}{4}\right)
\le e^{-s/4-s^3/12}\le1.\tag{9}
\]

For the penultimate inequality, use

\[
\log(1-s)\le-s-s^2/2-s^3/3,
\qquad \log(1+s/2)\le s/2.
\]

Thus

\[
G_a'(x_0)\ge-G_*/d=G_0'(0).\tag{10}
\]

We also need the value estimate

\[
V\le e^{-s}\le1,\tag{11}
\]

which follows from (5), \(\log C\le s^2\), \((d+1)\log B\le s\), and \(2\log(1-s)\le-2s-s^2\).

### All lower integer ranks: \(j\ge1\)

The exact factorization is

\[
F_{a,j}(z)=G_a(z)
\left(\frac{d+1-z-a}{k+z+a}\right)^j.
\]

Define

\[
B_j=F_{0,j}(0),\qquad
Z=\frac{kr}{u(d+1)}\le1,
\qquad T=-\frac{G_a'(x_0)}{G_*}.
\]

Then \(0<T\le1/d\), and

\[
-\frac{F_{a,j}'(x_0)}{B_j}
=Z^j\left[T+jV\left(\frac1u+\frac1r\right)\right].\tag{12}
\]

Since \(j\ge1\), we have \(Z^j\le Z\). Moreover,

\[
VZ\left(\frac1u+\frac1r\right)
=\frac{VkN}{u^2(d+1)}
\le\frac{N}{k(d+1)}
=\frac1k+\frac1{d+1}.
\]

Consequently,

\[
-\frac{F_{a,j}'(x_0)}{B_j}
\le\frac1d+j\left(\frac1k+\frac1{d+1}\right)
=-\frac{F_{0,j}'(0)}{B_j}.
\]

This proves (4) at \(x_0\). Convexity extends it to every \(x\ge d\sqrt a\). For \(a=0\), it is simply convexity of \(F_{0,j}\). ∎

## 6. The tie-free quadratic-cone theorem

### Theorem 4

For arbitrary

\[
0<x<d,\quad0<y<k,\quad0\le b\le a\le(x/d)^2,
\]

and integer \(1\le R\le k\), inequality (XS-R) holds. Neither a source tie nor target activity is assumed.

### Proof

For \(b=0\), convexity, (3), and (4) give the supporting-line chain

\[
\begin{aligned}
F_a(x)-(x+y)F_a'(x)
&\le F_a(0)-yF_a'(x)\\
&\le F_0(0)-yF_0'(0)\\
&\le F_0(-y).
\end{aligned}\tag{13}
\]

Convexity also gives

\[
F_a(x)-(x+y)F_a'(x)\le F_a(-y).
\]

For fixed \(y\), the function \(c\mapsto F_c(-y)\) is log-concave on \([0,a]\). Therefore

\[
F_b(-y)\ge\min\{F_0(-y),F_a(-y)\}.
\]

Both entries in this minimum dominate the tangent expression, proving (XS-R). ∎

### Immediate consequence

Theorem 2 places every active lower-unmatched configuration inside the cone of Theorem 4. Thus XS-right holds in every such configuration, without a regime split, without separate estimates for distant ranks, and without solving for the exact target-tie endpoint \(a_R\).

## 7. Consequences for XS, CURV, and singleton SK

Theorem L in the November addendum supplies

\[
F_b'(-y)\le\frac{F_a(x)-F_b(-y)}{x+y}.
\]

Theorem 4 supplies the opposite supporting inequality. Hence both sides of XS hold on every active lower-unmatched arc, and reflection covers the upper-unmatched arcs.

To make the curvature implication explicit, set

\[
\Phi(x,y)=\frac{yF_a(x)+xF_b(-y)}{x+y},\qquad
S=\frac{F_a(x)-F_b(-y)}{x+y}.
\]

Then

\[
\Phi_x=\frac{y}{x+y}(F_a'(x)-S)\ge0,
\qquad
\Phi_y=\frac{x}{x+y}(S-F_b'(-y))\ge0.
\]

Both \(x\) and \(y\) increase along the source tie. Using the handoff identities
\(A'=kdC>0\) and \(D'/C=K_{n,k,R}\Phi\), we obtain

\[
\frac{d^2D}{dA^2}\ge0.
\]

This proves CURV, using Theorem L as the previously established left-hand input.

The October maximum-principle and endpoint reductions then give

\[
\boxed{
 d_{n+1}\!\left(\frac{np+a}{n+1},\frac{nq+b}{n+1}\right)
 \le d_n(p,q)+(a-b)-d_n(p,q)(a-b),
}\tag{SK-singleton}
\]

for aligned pairs \(p\ge q\), \(a\ge b\); boundary cases follow from the established endpoint arguments and continuity. Independently ordering the two source pairs yields the usual unordered version with \(|a-b|\).

This conclusion uses the prior singleton reductions; this note is not a replacement for their independent audit. General two-block amalgamation does not follow merely by singleton iteration, and H89 remains a separate problem.

## 8. Diagnostics actually executed

The accompanying script `xs_right_quadratic_checks_2026-11-10.py` was run with:

- 1,000 exact rational quadratic-cone configurations, checking the anchor value, anchor slope, and full XS-right inequality, including arbitrary \(b\).
- 1,000 source ties at 90 decimal digits, checking the harmonic bound, the target-kernel inequality at the quadratic cap, its derivative comparison, and the cone inequality.
- A reduced run of every part of the original script: A; B with 100 ties; C with 300 ties; D with 300 sampled ties plus its fixed 20,000 scalar tests; E; F with 500 ties; G with 30 direct curvature configurations.

Every requested check passed. These checks are diagnostics; Sections 2–6 are the analytic proof.

The original-script integral-identity check had maximum relative error \(4.65\times10^{-23}\). The new 90-digit cone checks had minimum normalized XS-right slack approximately \(1.42256\times10^{-15}\). These sample minima are not claimed as universal quantitative margins.
