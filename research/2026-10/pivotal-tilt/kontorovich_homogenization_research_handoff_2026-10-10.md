# Research handoff: sharpened Kontorovich amalgamation and the 8/9 homogenization problem

**Snapshot:** 10 October 2026.  
**Researcher:** Christopher D. Long.  
**Purpose:** Continue the search for a short structural proof of sharpened binomial block amalgamation, and for a natural informative intermediate inequality explaining the sharp Bernoulli homogenization constant. This document consolidates the current conversation with earlier working notes recovered from the file library.

## 0. Read this first: status and the main conclusions

There are **two different principal inequalities**. Do not identify them or assume that proving one automatically proves the other.

- **Sharpened Kontorovich amalgamation (SK):** pooled binomial TV is at most `A + B - AB`, where `A,B` are the two source-block binomial TVs.
- **Sharp homogenization (H89):** heterogeneous Bernoulli-product TV is at least `8/9` of the binomial TV obtained by averaging the parameters.

The public version of Kontorovich's first paper still presents both sharp statements as conjectural; the version inspected is arXiv:2601.04079v3, dated 25 February 2026. Earlier conversations additionally report a longer unpublished proof of SK by Kontorovich. **That report is not an independently inspected proof in this handoff.** Our own notes contain substantial special cases and reductions, but no complete unrestricted two-block proof. Keep the bibliographic status, the private report, and our independent proof status separate. [P1; N1]

### Evidence labels

**Working proof** means an analytic proof is present in an identified project note; this handoff is not a fresh referee report or formal verification of that entire proof. **Derived here** means a short consequence of those working-proof results is explicitly explained below. **Conjecture** means the missing assertion has not been proved in the recovered notes. **Numerical evidence** is not a proof. **Exact obstruction** means an explicit counterexample to a particular proposed strengthening or proof step, not necessarily to SK or H89.

### Status table

| Item | Status at this snapshot |
|---|---|
| SK for every split of total dimension at most four | Working proofs; the 7 October note supplies the missing `3+1` case, retaining earlier `2+2` and smaller cases. |
| Arbitrary-offset dilution in every dimension | Working proof in the 10 October note. |
| Singleton SK at every target likelihood tie | Working proof, using degree drop and a common-component decomposition. |
| Singleton SK at extreme target ranks; relevant source endpoints; matching source ties | Working proofs. |
| General unequal-singleton SK | Not completed in our notes; reduced to unmatched source-tie arcs and an explicit curvature problem. |
| General two-block SK | Not completed in our notes; singleton iteration alone is insufficient. |
| Sample-size supporting-line theorem, arbitrary law with an integer mean budget | Working proof for fixed monotone tests; not arbitrary-mixture TV. |
| General two-type composition-chord/supporting-line statement | Conjectural. |
| Active adjacent-threshold singleton and two-block refinements | Conjectural beyond their established special cases. |
| H89 in dimension two | Working proof, with the sharp constant and an exact fixed-means envelope. |
| Dimension-three bound with constant `9/10` | Working proof for all finite gaps, unordered parameters, boundaries, and ties. |
| `9/10` for `n >= 3` with at most three changing coordinates | Derived here from the dimension-three theorem and arbitrary-offset dilution; no general SK assumption is needed anymore. |
| H89 in all dimensions | Unresolved in the recovered notes. |
| Explicit likelihood-moment intermediate certificate | Working proof, exact for a singleton plus a homogeneous block; insufficient by itself for H89. |

Sources: [N1–N5]. The higher-dimensional sparse consequence is explained in §7.4.

### Answer to the motivating “natural intermediate object” question

The idea has been pursued for **both** inequalities, but at different levels of completion.

For SK, the leading precise candidates are a composition supporting line, an active-threshold comparison, and source-tie curvature supported by an explicit positional reserve. These are substantive stronger statements, not merely a definition of an extremal value.

For H89, **dimension two already has a proved mean-dependent strengthening whose worst coefficient is exactly `8/9`**; see §7.2. In arbitrary dimension, the likelihood-ratio distribution and the information lost on taking the count are natural objects. A computable intermediate certificate has been proved, but it does not yet give the universal `8/9` bound.

Thus, “we suspect a natural stronger inequality for both” is fair. “We have identified and proved the all-dimensional stronger inequality for both” is not. A single principle explaining both remains a research possibility, not an established reduction.

---

## 1. Notation and the two targets

Throughout,

\[
\operatorname{TV}(P,Q)=\frac12\sum_x|P(x)-Q(x)|,
\qquad
\Omega(P,Q)=1-\operatorname{TV}(P,Q).
\]

For binomial laws put

\[
d_n(p,q)=\operatorname{TV}(\operatorname{Bin}(n,p),\operatorname{Bin}(n,q)),
\qquad \Omega_n(p,q)=1-d_n(p,q),
\]

with `d_0=0`, `Omega_0=1`, and

\[
x\oplus y=x+y-xy.
\]

For a parameter vector use a separate symbol:

\[
P_{\mathbf p}=\bigotimes_{i=1}^n\operatorname{Ber}(p_i),
\qquad
V_n(\mathbf p,\mathbf q)=\operatorname{TV}(P_{\mathbf p},P_{\mathbf q}),
\qquad
\bar p=\frac1n\sum_i p_i.
\]

The Poisson–binomial **count** distance is

\[
C_n(\mathbf p,\mathbf q)
=\operatorname{TV}\!\left(\sum_i\operatorname{Ber}(p_i),
                          \sum_i\operatorname{Ber}(q_i)\right).
\]

Always distinguish `V_n`, `C_n`, and `d_n(bar p,bar q)`. Taking the count gives `C_n <= V_n`; it does not in general preserve product TV. For homogeneous product laws, the count is sufficient and the product and binomial TVs agree. [N3; P1]

### (SK): sharpened binomial block amalgamation

Let `m,n >= 1`, `N=m+n`, and

\[
U=\frac{mp+na}{N},\qquad V=\frac{mq+nb}{N},
\qquad A=d_m(p,q),\quad B=d_n(a,b).
\]

The target is

\[
\boxed{d_N(U,V)\le A\oplus B,}
\tag{SK}
\]

or equivalently

\[
\boxed{\Omega_N(U,V)\ge\Omega_m(p,q)\Omega_n(a,b).}
\]

One can assume `p >= q` and `a >= b`: independently ordering the source pairs preserves their distances and midpoints and expands the pooled parameter interval at its fixed midpoint. This alignment reduction is elementary and is included in [N1, N5].

### (H89): heterogeneous-product homogenization

\[
\boxed{V_n(\mathbf p,\mathbf q)
\ge\frac89\,d_n(\bar p,\bar q).}
\tag{H89}
\]

Write

\[
\kappa_n=\inf_{d_n(\bar p,\bar q)>0}
\frac{V_n(\mathbf p,\mathbf q)}{d_n(\bar p,\bar q)}.
\]

The conjecture is `kappa_n >= 8/9` for all `n`; the universal constant cannot exceed `8/9`, already because of a two-coordinate limiting family. [N3; P1]

### Why SK does not directly imply H89

For the product of the two source experiments, elementary product-overlap comparison gives

\[
\operatorname{TV}(P_1\otimes P_2,Q_1\otimes Q_2)\le A\oplus B.
\]

SK also bounds the pooled binomial distance **above** by `A oplus B`. These are two upper bounds by the same quantity, not a comparison between their left sides. Likewise, iterating SK over singleton blocks retains the crude coordinate-overlap product, not the exact heterogeneous-product TV. This logical distinction must survive any proposed induction.

---

## 2. Thresholds, beta kernels, and likelihood ties

Set

\[
b_{n,j}(x)=\binom njx^j(1-x)^{n-j},
\qquad T_{n,r}(x)=\Pr\{\operatorname{Bin}(n,x)\ge r\},
\]

\[
h_{n,r}(p,q)=T_{n,r}(p)-T_{n,r}(q),
\qquad E_{n,r}=1-h_{n,r}.
\]

For ordered parameters,

\[
d_n(p,q)=\max_{1\le r\le n}h_{n,r}(p,q),
\qquad
h_{n,r}(p,q)=n\int_q^p b_{n-1,r-1}(x)\,dx.
\tag{TH}
\]

Extend `h_{n,0}=h_{n,n+1}=0` when adjacent-rank formulas use endpoints. The derivative is

\[
T'_{n,r}(x)=n b_{n-1,r-1}(x).
\]

For `0<q<p<1`, the real likelihood crossing is

\[
c_n(p,q)=
n\frac{\log((1-q)/(1-p))}
{\log(p/q)+\log((1-q)/(1-p))}.
\]

Rank `r` is active exactly when `r-1 <= c_n(p,q) <= r`. At an interior atom tie

\[
b_{n,k}(p)=b_{n,k}(q),
\]

both ranks `k` and `k+1` are active. The crossing is increasing in each endpoint, as seen from

\[
\frac{c_n(p,q)}n=
\frac{\int_q^p x[x(1-x)]^{-1}\,dx}
     {\int_q^p [x(1-x)]^{-1}\,dx}.
\]

**Activity restrictions matter.** Several proposed comparisons fail for arbitrary fixed ranks but are plausible for the actual maximizing rank. A proof may work within a likelihood cell, but must explicitly handle switches and ties. [N1, §§2–6 and appendix; N2]

---

## 3. The strongest recent SK progress

### 3.1 Arbitrary-offset dilution: working proof

For every `n>=1`, `ell>=0`, and `p,q,c in [0,1]`,

\[
\boxed{
d_{n+\ell}\!\left(\frac{np+\ell c}{n+\ell},
                  \frac{nq+\ell c}{n+\ell}\right)
\le d_n(p,q).
}
\tag{DIL}
\]

This proves SK whenever one block is identical under both hypotheses. It strengthens the older endpoint-offset result `c=0,1`. The one-step proof uses source-tie parametrization, a positive expansion yielding a convex function, a mean-zero two-point convex-order argument, a chord bound in **source TV**, and clipping for one exceptional matching rank. Iterating the one-step theorem proves arbitrary `ell`. [N1, Theorem 6.1]

A direct consequence is monotonicity of

\[
m\longmapsto d_m(\lambda/m,\mu/m),\qquad
m\ge\max\{1,\lambda\},\quad \lambda\ge\mu\ge0,
\]

with limit `TV(Pois(lambda),Pois(mu))`. This is recorded in [N1].

### 3.2 Every target likelihood tie in the singleton problem

Here set

\[
N=n+1,\quad\eta=a-b,\quad
U=\frac{np+a}{N},\quad V=\frac{nq+b}{N},
\quad p\ge q,\ a\ge b.
\]

If `b_{N,j}(U)=b_{N,j}(V)` at an interior count, then

\[
d_N(U,V)=d_{N-1}(U,V).
\tag{DROP}
\]

This is an exact Pascal-identity degree drop **at the target parameters**.

The common-component estimate is

\[
\Omega_\ell(U,V)
\ge\left(1-\frac\eta N\right)^\ell\Omega_\ell(p,q).
\tag{CCOMP}
\]

Indeed, with `w=1-eta/N` and `M(x)=(nx+b)/(N-eta)`,

\[
\operatorname{Ber}(U)=\frac\eta N\delta_1+w\operatorname{Ber}(M(p)),
\qquad
\operatorname{Ber}(V)=\frac\eta N\delta_0+w\operatorname{Ber}(M(q)).
\]

The affine map `M` is a common Bernoulli channel. Retain the all-common component in the products and apply data processing. Combining CCOMP with DROP gives

\[
\Omega_N(U,V)
\ge(1-\eta/N)^n\Omega_n(p,q)
\ge(1-\eta)\Omega_n(p,q).
\]

Do not replace this argument by deleting a source coordinate without preserving the pooled means. [N1, §2]

### 3.3 Matching source ties: clipping pays for the singleton

At `b_{n,k}(p)=b_{n,k}(q)=C`, let `A=d_n(p,q)`. For the matching target rank `R=k+1`, the beta superlevel-interval argument gives

\[
h_{n+1,k+1}(U,V)\le A+C\eta\le A+(1-A)\eta.
\tag{CLIP}
\]

The second inequality uses the fact that the common tied atom contributes to overlap: `C<=1-A`. This estimate is established and is the exceptional-rank input in the dilution proof. [N1, §3]

### 3.4 Small dimensions and the first remaining finite cases

The 7 October note proves unrestricted `3+1` amalgamation and retains the previously proved `2+2` and smaller cases. Hence all splits with total size at most four are covered in the working notes. The exact fixed-gap minima used in these arguments include

\[
\min_{p-q=\delta}d_3(p,q)
=\frac\delta3\left(2+\sqrt{4-3\delta^2}\right),
\qquad
\min_{p-q=\delta}d_4(p,q)
=\frac\delta2(3-\delta^2).
\]

The `3+1` proof combines a concave beta interval-mass envelope with a tangent identity at a minimizing source tie, plus the extreme-rank theorem. For `4+1`, the central and extreme target ranks are handled, leaving ranks two and four as reflected versions of the next unequal-singleton obligation. The first genuinely two-block split beyond total four is `3+2`. Dilution now settles the common-block subfamilies, not the general changing-block cases. [N5, §§1–3; N1]

---

## 4. The concrete remaining singleton route

### 4.1 Maximum principle: where a counterexample would have to live

For fixed `n,a,b`, the original singleton slack is

\[
S(p,q)=\Omega_{n+1}(U,V)-(1-\eta)\Omega_n(p,q).
\]

The working maximum-principle proof shows that a negative global minimum must occur at an interior **source atom tie**, with a unique unmatched active target rank. The diagonal, source endpoints, target ties, and matching source ties are already covered. The smooth-source-cell argument uses a source-tail coordinate in which a relevant target tail is strictly concave. [N1, Proposition 4.1]

### 4.2 Parametrize the source tie; use source TV as the coordinate

For `1<=k<=n-1`, set

\[
q(t)=\frac{e^{kt}-1}{e^{nt}-1},\qquad
p(t)=e^{(n-k)t}q(t),\qquad t>0.
\]

Then `b_{n,k}(p)=b_{n,k}(q)=C(t)`. With `A(t)=d_n(p(t),q(t))`,

\[
A'=k(n-k)C>0,
\qquad
\frac{C'}C=-\frac{(np-k)(k-nq)}{p-q},
\]

\[
p'=\frac{p(1-p)(k-nq)}{p-q},\qquad
q'=\frac{q(1-q)(k-np)}{p-q}.
\]

For a fixed active target rank `R`, put

\[
D(t)=h_{n+1,R}(U(t),V(t)).
\]

### 4.3 Curvature conjecture (CURV)

On every arc where `R != k+1` is active,

\[
\boxed{
D''+\frac{(np-k)(k-nq)}{p-q}D'\ge0.
}
\tag{CURV}
\]

Equivalently, `d²D/dA² >= 0`. This would make

\[
S=\eta+(1-\eta)A-D
\]

concave in `A` along each such arc. The arc endpoints are paid by target ties, clipping, the diagonal limit, or the full-gap limit. Together with the maximum principle, CURV would prove every singleton instance of SK.

**Status:** proved for equal singleton parameters `a=b` through the dilution argument; unproved for general `a>b`. The analogous curvature statement with arbitrary inactive target ranks is false. [N1, §5]

### 4.4 A sufficient cross-support inequality

Write

\[
d=n-k,\quad x=np-k>0,\quad y=k-nq>0,
\]

and, for `R<=k`,

\[
F_c(z)=
\frac{(k+z+c)^{R-1}(d+1-z-c)^{n-R+1}}
     {(k+z)^{k-1}(d-z)^{d-1}},
\qquad -k<z<d.
\]

Each `F_c` is convex for `0<=c<=1`. Expanding the numerator gives a positive sum of monomials `u^{-alpha}w^beta`, with `u+w=n`, `alpha>=0`, and integer `beta`; the sign restrictions prove convexity.

On the source tie,

\[
\frac{D'}C=K_{n,k,R}
\frac{yF_a(x)+xF_b(-y)}{x+y},
\qquad
K_{n,k,R}=\frac{\binom n{R-1}}{\binom nk}
\left(\frac n{n+1}\right)^n.
\]

For `a=b=c`, the last quotient is `E F_c(Z)`, where `Z` takes `x,-y` with probabilities `y/(x+y),x/(x+y)`. It is a mean-zero two-point law increasing in convex order as either endpoint spreads. Since both `x,y` increase along the tie, this proves the needed dilution curvature.

For `a>b`, a sufficient replacement is

\[
\boxed{
F_b'(-y)\le\frac{F_a(x)-F_b(-y)}{x+y}\le F_a'(x),
}
\tag{XS}
\]

under the **source-tie relation and active-target constraint `R<=k`**. Reflection covers `R>=k+2`.

XS makes both partial derivatives of the weighted quotient nonnegative and therefore implies CURV. **It is a sufficient strengthening, not an established equivalence to CURV.** A negative partial derivative would not by itself refute nonnegative variation along the constrained source-tie curve.

Do not splice `F_b` on the negative half-line and `F_a` on the positive half-line and call the result convex: for `a>b`, `F_a(0)<F_b(0)`, so this splice has a downward jump. The unresolved issue is whether target activity supplies the necessary compensation. [N1, §6]

---

## 5. Natural stronger SK statements

These are distinct candidates. No equivalence among all of them has been established.

### 5.1 Composition-chord / composition supporting-line conjecture

Let `N=m+n` and use the source parameters from §1. For `j=0,...,N`, set

\[
P_j=\operatorname{Bin}(j,p)*\operatorname{Bin}(N-j,a),
\qquad
Q_j=\operatorname{Bin}(j,q)*\operatorname{Bin}(N-j,b),
\]

\[
\Phi_R(j)=P_j([R,N])-Q_j([R,N]),
\qquad H=d_m(p,q)\oplus d_n(a,b).
\]

For ordered source pairs, the proposed stronger assertion is

\[
\boxed{\mathbb E\Phi_R(J)\le H
\quad\text{for every law on }\{0,\ldots,N\}\text{ with }\mathbb EJ=m.}
\tag{CSL}
\]

The preceding conversation used the opposite sign `G_R=Q_j([R,N])-P_j([R,N])` and an absolute value. With ordered parameters these are the same statement after the sign convention is adjusted. Unordered versions require both signs; ordering each coordinate type enlarges the available tail difference.

Why this implies SK: for

\[
J\sim\operatorname{Bin}(N,m/N),
\]

the mixed laws are exactly `Bin(N,U)` and `Bin(N,V)`. Thus CSL applies to each target threshold and then one takes their maximum.

Why this is a non-tautological strengthening: it controls every mean-preserving composition randomization, not only this binomial law.

The finite mean-constrained linear program reduces to two-point laws. Equivalently, for every `i<m<j`, one needs

\[
\frac{(j-m)\Phi_R(i)+(m-i)\Phi_R(j)}{j-i}\le H,
\]

along with `Phi_R(m)<=H`. The latter follows from ordinary convolution/data processing and the product-overlap bound. Equivalently there must exist a slope `s_R` such that

\[
\Phi_R(j)\le H+s_R(j-m)\quad(0\le j\le N),
\]

with feasibility condition

\[
\max_{j>m}\frac{\Phi_R(j)-H}{j-m}
\le
\min_{i<m}\frac{H-\Phi_R(i)}{m-i}.
\]

**Status:** general CSL is unproved. Earlier discussions report numerical support, but no complete archived run for its full quantifiers was inspected for this handoff. [N2; current conversation]

### 5.2 Established sample-size supporting-line theorem

For `p>=q`, an integer `m>=1`, and a fixed rank `R>=1`, there is `s>=0` such that

\[
h_{j,R}(p,q)\le d_m(p,q)+s(j-m)\qquad(j\ge0).
\]

Consequently, for every nonnegative integer-valued `J` with `EJ<=m`,

\[
\boxed{\mathbb E h_{J,R}(p,q)\le d_m(p,q).}
\tag{SSR}
\]

The proof combines normalized profile majorization

\[
\frac{(h_{n+1,1},\ldots,h_{n+1,n+1})}{n+1}
\prec
\frac{(h_{n,1},\ldots,h_{n,n})}{n}
\]

with a concave cap of the fixed-threshold row. In particular,

\[
\frac{d_N(p,q)}N\le\frac{d_m(p,q)}m\quad(N\ge m).
\]

The majorization comes from a predictive birth kernel for mixed binomials with increasing posterior means; the positive increments of a fixed-threshold row are log-concave. SSR also covers bounded increasing tests and independent common integer-valued noise.

SSR proves the CSL subfamily whose common second type is `a=b=0`; complementation gives `a=b=1`. It does **not** prove CSL for arbitrary common interior `a=b=c`: the noise `Bin(N-J,c)` depends on `J`. The newer dilution theorem proves SK for such `c`, not automatically the stronger arbitrary-`J` statement. [N2]

### 5.3 Active adjacent-threshold singleton refinement

For an active target rank `R`, conjecture

\[
\boxed{
h_{n+1,R}(U,V)
\le\max\{h_{n,R-1}(p,q),h_{n,R}(p,q)\}\oplus\eta.
}
\tag{ADJ}
\]

This implies singleton SK and retains more positional information than source TV alone. The recovered note reduces ADJ to the lower-singleton endpoint `b=0`, using source endpoint proofs, complementation, and matching-source-tie clipping. The remaining endpoint assertion is

\[
E_{n+1,R}\!\left(\frac{np+a}{n+1},\frac{nq}{n+1}\right)
\ge(1-a)\min\{E_{n,R-1}(p,q),E_{n,R}(p,q)\},
\]

again only for an active target rank. The target-tie theorem for the original SK does not automatically prove this stronger right-hand side. [N1, §3]

### 5.4 Active two-block adjacent-rank refinement

For an active target rank `R`, a proposed full-block strengthening is

\[
\boxed{
h_{m+n,R}(U,V)
\le
\max_{\substack{0\le r\le m+1,\ 0\le s\le n+1\\r+s\in\{R,R+1\}}}
\bigl[h_{m,r}(p,q)\oplus h_{n,s}(a,b)\bigr].
}
\tag{TB}
\]

It specializes to ADJ when one block is a singleton and would imply SK in general. It has survived reported random checks and targeted minimization, but is unproved.

**Critical warning:** even proving every singleton instance of SK would not establish the full block theorem. Iterating singleton bounds across the second block yields `(1-|a-b|)^n`, while the desired factor is `Omega_n(a,b)`, which can be larger. A successful two-block argument must preserve the block's genuine testing overlap. [N1, §7]

---

## 6. The positional reserve: a precise version of the beta-kernel idea

An informal “beta log-chord/cancellation-reserve” direction was mentioned in the preceding conversation. **No separately named, fully specified log-chord theorem was recovered.** Do not turn that phrase into an established lemma. The following exact positional identity is a concrete formulation that is present in the notes.

For the singleton problem, let `delta=p-q`, `eta=a-b`, `A=d_n(p,q)`, and fix rank `R`. Put

\[
f=b_{n,R-1},
\]

and let `S_delta` be its superlevel interval of length `delta`, with endpoint height `C`. Define

\[
\tau=d_n(\sup S_\delta,\inf S_\delta),\qquad I=[V,U],
\]

\[
\Lambda_C(I)=
\int_{S_\delta\setminus I}(f-C)\,dx+
\int_{I\setminus S_\delta}(C-f)\,dx\ge0.
\]

Because `(n+1)|I|=n delta+eta`, exact decomposition gives

\[
\boxed{h_{n+1,R}(U,V)=\tau+C\eta-(n+1)\Lambda_C(I).}
\tag{POS-ID}
\]

The desired rank inequality is therefore equivalent to

\[
\boxed{(n+1)\Lambda_C(I)
\ge \tau-A+\eta\{C-(1-A)\}.}
\tag{POS}
\]

If `tau<=A`, the right side is nonpositive because `C<=1-tau`; this is already covered. The remaining outward configurations have `tau>A`, requiring quantitative control of the target interval's actual position.

This identity is not itself a solution: POS is an exact reformulation of the missing rank estimate. Its value is that it separates the interval-mass excess, unused common-atom overlap, and the loss forced by target position. Using only the missed excess on one side throws away part of the reserve. [N5, §3; N6]

For the remaining `4+1`, `R=2` case, with `R_0=1-tau-C`,

\[
5\Lambda_C(I)\ge(1-\eta)(\tau-A)-\eta R_0.
\]

A useful rational parametrization of the outer source tie is

\[
D=1+z+z^2+z^3,\quad B=1+z+z^2,\quad
p_\delta=D^{-1},\quad q_\delta=z^3D^{-1},\quad
\delta=(1-z^3)/D,\quad 0\le z\le1,
\]

\[
C=\frac{4z^3B^3}{D^4},\quad
\tau=\frac{(1-z)B^4}{D^3},\quad
R_0=\frac{z^4B^4+6z^6B^2+4z^9B+z^{12}}{D^4}.
\]

Together with `T_{5,2}(x)=10x²-20x³+15x⁴-4x⁵`, this is a finite algebraic interface for a cellwise certificate, not an existing certificate. [N5]

---

## 7. Progress on H89

### 7.1 Exact reduction to coordinatewise ordered pairs

For prescribed means with `sum p_i >= sum q_i`, a product Markov channel can remove oppositely directed coordinate differences while preserving both sums. It produces `p' >= q'` with

\[
V_n(\mathbf p',\mathbf q')\le V_n(\mathbf p,\mathbf q).
\]

The construction pairs a positive gap with a negative gap, contracts one or both through affine Bernoulli channels, and removes at least one nonzero difference per step. It terminates in finitely many steps.

Thus fixed-means minimization, and hence H89, reduces exactly to ordered pairs in every dimension. This does not require SK or dilution. The channel depends on the specific pair; it is not a universal homogenization kernel. [N3, §2]

### 7.2 Dimension two: a proved natural refinement and the sharp constant

Let

\[
a=\frac{p_1+p_2}{2},\quad b=\frac{q_1+q_2}{2},\quad s=a+b-1.
\]

The working theorem is

\[
\boxed{
V_2(\mathbf p,\mathbf q)
\ge\frac{2}{2+|s|-s^2}\,d_2(a,b)
\ge\frac89d_2(a,b).
}
\tag{H2-MEAN}
\]

The coefficient is minimized at `|s|=1/2`, since `2+|s|-s²=9/4-(|s|-1/2)²`.

**This is already a non-vacuous affirmative answer to the motivating question in dimension two:** `8/9` is the worst-case constant of an explicit mean-dependent inequality. There is no established all-dimensional extension of this exact formula in the recovered notes.

For ordered pairs put `d_i=p_i-q_i`, `d=(d_1+d_2)/2`, `x=(d_1-d_2)/2`, `r_i=(p_i+q_i)/2`, `y=(r_1-r_2)/2`. The exact elementary identities are

\[
V_2=d+\max\{|x|,|ds-2xy|\},\qquad d_2(a,b)=d(1+|s|).
\]

They expose the balance between a coordinate test and a joint test. Sharpness comes from

\[
\mathbf p=(1,1/2+\varepsilon),\qquad
\mathbf q=(1-2\varepsilon,1/2),
\]

for which

\[
V_2=2\varepsilon,\qquad
d_2(\bar p,\bar q)=\frac94\varepsilon-\frac34\varepsilon^2,
\qquad
\frac{V_2}{d_2}=\frac8{9-3\varepsilon}\longrightarrow\frac89.
\]

The sharp ratio is not attained at a nonzero mean gap. Near extremizers approach a boundary coordinate, another coordinate near `1/2`, and a changing-coordinate gap ratio `2:1`, up to reflection and permutation. [N3, §3]

The exact fixed-means minimum is also available. For `a>b`, let

\[
d=a-b,\quad s=|a+b-1|,\quad C=1-s-d,\quad
J=\sqrt{(s-d)^2+4C}.
\]

Then

\[
\min_{\substack{p_1+p_2=2a\\q_1+q_2=2b}}V_2
=
\begin{cases}
(2-s+d-J)/2,&J\ge1,\\
d(1+s)-C^2/4,&J\le1.
\end{cases}
\]

An explicit boundary optimizer is given in [N3, §4]. This is useful structural information, not a proved reduction of higher-dimensional minimizers to two coordinates.

### 7.3 Dimension three: a finite-gap 9/10 theorem

The 27 September note proves

\[
\boxed{V_3(\mathbf p,\mathbf q)\ge\frac9{10}d_3(\bar p,\bar q).}
\tag{H3}
\]

The proof is independent of SK and includes all means, finite gaps, boundaries, unordered pairs, and atom ties. It does not identify the sharp `kappa_3`. The note cites an earlier endpoint-mode construction giving the upper bound `0.9249523465...`; that earlier construction was not re-audited for this handoff. [N4]

The decisive replacement for a hoped-for noncancelling path is **signed midpoint calculus**. With `r=(p+q)/2`, `d=p-q>=0`, `Delta=sum d_i`, and

\[
\mathcal I(r,d)=\frac12\sum_x|DP_r(x)[d]|,
\]

an increasing test on the three-cube has third mixed derivative at least `-2`. Consequently,

\[
V_3\ge\mathcal I(r,d)-\tfrac12d_1d_2d_3
\ge\mathcal I(r,d)-\Delta^3/54.
\]

Coordinate and majority tests control middle midpoints. A specially chosen all-success/single-failure test has nonnegative higher mixed terms near an endpoint; a separate all-success bound handles larger gaps. Their scalar comparisons give H3. A tangent bound must not be integrated into a finite-gap claim without paying for sign changes. [N4, §§2–4]

The note also proves an all-dimensional endpoint-midpoint certificate. If `mu=sum r_i>=n-1`, set

\[
R=\max_i r_i,\quad A=\prod_i r_i,\quad
C=R(\mu-(n-1))+\sum_i r_i(1-r_i).
\]

Then, where defined and by continuity at degeneracies,

\[
V_n(\mathbf p,\mathbf q)\ge\Delta A/C.
\]

This is an actual finite-gap test certificate, not merely an infinitesimal bound. [N4, endpoint-midpoint proposition in §3]

### 7.4 New consolidation consequence: the sparse 9/10 result is now unconditional on general SK

For `n>=3`, suppose `p_i=q_i` outside at most three coordinates. Choose exactly three coordinates containing all changes. The remaining common product factor does not alter source TV. Write `a,b` for the means of the selected three coordinates, and `c` for the mean parameter in the common complement. Then DIL gives

\[
d_n\!\left(\frac{3a+(n-3)c}{n},\frac{3b+(n-3)c}{n}\right)
\le d_3(a,b).
\]

Combining with H3 proves

\[
\boxed{V_n(\mathbf p,\mathbf q)\ge\frac9{10}d_n(\bar p,\bar q).}
\]

For `n=3` there is no complement. Thus the conditional sparse corollary in the September note no longer needs unrestricted SK: the October dilution theorem is enough. This is a short synthesis of [N1] and [N4], not a claimed proof of configurations with four or more changing coordinates.

For `n=2`, use the sharp `8/9` theorem, not `9/10`.

---

## 8. A genuine intermediate object for H89: likelihood information inside count layers

For interior product laws `P,Q`, let `L=P/Q` and `S=sum X_i`. The exact loss on taking the count is

\[
V_n-C_n=
\frac12\sum_tQ(S=t)
\left(\mathbb E_Q[|L-1|\mid S=t]
-\left|\mathbb E_Q[L-1\mid S=t]\right|\right).
\tag{LOSS}
\]

It measures cancellation inside each count layer. It is not a bound on the difference between count TV and the homogenized-binomial TV. [N5, §6]

### 8.1 Sharp bounded-moment inequality and rational certificate

If `W in [ell,u]`, `m=E W`, `K=E W²`, and `b(m)=u` for `m>=0`, `b(m)=ell` otherwise, then

\[
\mathbb E|W|-|m|
\ge\frac{2}{u-\ell}[K-b(m)m]_+.
\]

This is sharp with the specified interval and first two moments; when the lower bound is positive, an extremizer has support in `{ell,0,u}`.

For each count `t`, define

\[
p_t=P(S=t),\quad q_t=Q(S=t),\quad
C_t=\sum_{S(x)=t}\frac{P(x)^2}{Q(x)},
\]

\[
l_t=\min_{S(x)=t}L(x),\quad u_t=\max_{S(x)=t}L(x).
\]

When `l_t<1<u_t`, let `e_t=u_t` if `p_t>=q_t`, otherwise `e_t=l_t`, and set

\[
D_t=\frac{[C_t-(1+e_t)p_t+e_tq_t]_+}{u_t-l_t}.
\]

Set `D_t=0` on the other layers. Then

\[
\boxed{C_n+\sum_tD_t\le V_n.}
\tag{MOM}
\]

This is a **computable non-tautological intermediate lower bound**. It is exact when every count layer has at most two distinct likelihood ratios, in particular for a singleton plus a homogeneous block. The generating polynomials for `p_t,q_t,C_t`, together with sorting coordinate likelihood slopes, give `O(n²)` arithmetic operations; this is not a bit-complexity claim.

The certificate works for any finite partition, and refining the partition cannot decrease it. Recording `(S, X_i : i in J)` gives a monotone refinement hierarchy. The missing issue is a dimension-uniform estimate of how much refinement is needed or how its gains pay for homogenization. [N5, §6]

### 8.2 Geometric bridge and Newton covariance defects

Let

\[
B=\sum_x\sqrt{P(x)Q(x)},\qquad
\mu(x)=\frac{\sqrt{P(x)Q(x)}}B,\qquad
Y=\tfrac12\log(P/Q)=c+\sum_i a_iX_i.
\]

Then `mu` is product Bernoulli and

\[
V_n=B\mathbb E_\mu|\sinh Y|.
\]

Conditioning on the count makes the covariance matrix a fixed-count weighted-sampling covariance. Its row sums vanish and its off-diagonal entries are nonpositive, yielding

\[
\boxed{
\operatorname{Var}(Y\mid S=t)
=\sum_{i<j}(a_i-a_j)^2[-\operatorname{Cov}(X_i,X_j\mid S=t)].
}
\]

The covariance factors have explicit elementary-symmetric-polynomial/Newton-defect formulas. For two homogeneous blocks, this becomes

\[
(a_1-a_2)^2\operatorname{Var}(J\mid S=t),
\]

with `J` a noncentral hypergeometric-type first-block count. This precisely identifies how differing coordinate likelihood slopes create information that the total count discards. It suggests a concrete bridge to hypergeometric convex-order tools, but it does not yet prove H89. [N5, §7]

### 8.3 Valid homogeneous common-mass structure, with a normalization warning

For a homogeneous block of size `h`, amplitudes `alpha,beta>0`, and parameters `b,c`, the per-configuration common weights are

\[
a_j=\min\{\alpha b^j(1-b)^{h-j},\beta c^j(1-c)^{h-j}\}.
\]

They do not include `binom(h,j)`. The corresponding homogenized generating polynomial is Lorentzian. With external fields and normalized coordinate means `mu_i`, the note proves covariance bounds, off-diagonal nonpositivity, and

\[
\sum_j|\operatorname{Cov}(X_i,X_j)|\le2\mu_i(1-\mu_i)\le\tfrac12.
\]

These results keep the coefficient sequence fixed. Translating the external fields back into normalized Bernoulli probabilities **co-updates the amplitudes** by the two product partition functions. Keeping amplitudes fixed while separately renormalizing the hypotheses changes the likelihood switch. Therefore the covariance theorem is not a free Hessian-sign theorem for arithmetic-mean homogenization. [N5, §5]

---

## 9. Exact obstructions: do not repeat these failed routes

### 9.1 The proposed variance interpolation for composition laws is false

The preceding conversation proposed

\[
|\mathbb EG_R(J)|\le V_0+
\frac{\operatorname{Var}J}{mk}(U_0-V_0),
\]

where `U_0=A oplus B` and `V_0=TV(P_m,Q_m)`.

Use the preceding conversation's notation `m=k=3`, `(a,b,c,d)=(1,0,0,1)`. Then `P_j=delta_j`, `Q_j=delta_{6-j}`, `U_0=1`, `V_0=0`. Take

\[
\Pr(J=2)=3/4,\qquad\Pr(J=6)=1/4.
\]

At rank three, `EJ=3`, `Var J=3`, and `|E G_3(J)|=1/2`, but the proposed bound is `1/3`. This refutes that variance formula, not CSL. **Rechecked exactly in this handoff.**

### 9.2 Universal positive-retention Blackwell domination fails

Take

\[
\mathbf p=(1/10,9/10),\qquad\mathbf q=(1/5,2/5).
\]

The heterogeneous likelihood ratio `P/Q` has maximum `81/32`; the homogenized pair, with parameters `1/2` and `3/10`, has maximum `25/9`. At threshold `t=13/5`, the stop-loss functional

\[
\mathcal S_t(P,Q)=\sum_x(P(x)-tQ(x))_+
\]

is zero for the heterogeneous experiment and `2/125` for the homogenized experiment.

Thus no inequality `S_t(heterogeneous)>=c S_t(homogeneous)` can hold for every threshold with any fixed `c>0` for this pair. In particular, the heterogeneous experiment cannot Blackwell-dominate the homogenized experiment retained with any positive probability and otherwise replaced by a **labelled common erasure**. This is the precise meaning of the retention obstruction; it is not a claim about every possible unlabelled degradation.

H89 concerns the balanced threshold `t=1`, so it is not refuted. **Rechecked exactly in this handoff.**

### 9.3 Random labels lose overlap if forgotten too late

The valid inequality

\[
\Omega_N(U,V)\ge
\mathbb E[\Omega_J(p,q)\Omega_{N-J}(a,b)],
\quad J\sim\operatorname{Bin}(N,m/N),
\]

does not finish SK. For `m=n=2` and both source pairs `(3/5,2/5)`,

\[
\mathbb E[\Omega_J\Omega_{4-J}]
=381/625=0.6096
<16/25=0.64=\Omega_2^2.
\]

A successful label-randomization proof must retain the extra overlap created when labels are forgotten. **Rechecked exactly.** [N1]

### 9.4 SSR does not give TV control for arbitrary sample-size mixtures

Let `p=2/3`, `q=1/3`, `P(J=1)=5/6`, `P(J=7)=1/6`, so `EJ=2`. With `J` hidden,

\[
\operatorname{TV}(\operatorname{Bin}(J,p),\operatorname{Bin}(J,q))
=2320/6561>1/3=d_2(p,q),
\]

whereas the largest fixed-tail difference is `1886/6561<1/3`. Randomizing sample size can destroy single crossing. **Rechecked exactly.** [N2]

### 9.5 The fixed-row shape proof does not extend to a common interior type

For `N=4`, first type `(9/10,2/5)`, common second type `1/2`, and rank one, the composition row is

\[
0,\ 1/16,\ 7/80,\ 43/400,\ 259/2000.
\]

Its positive increments are

\[
1/16,\ 1/40,\ 1/50,\ 11/500,
\]

which decrease and then increase. This defeats the old increment-shape extension, not CSL. **Rechecked exactly.** [N2]

### 9.6 Two-coordinate H89 cannot be applied inside an arbitrary independent context

For `0<eps<1/2`, let

\[
\mathbf p=(1,0,\varepsilon),\qquad
\mathbf q=(1-\varepsilon,0,0).
\]

Homogenizing just the first two coordinates gives

\[
\widetilde{\mathbf p}=(1/2,1/2,\varepsilon),\qquad
\widetilde{\mathbf q}=((1-\varepsilon)/2,(1-\varepsilon)/2,0).
\]

Then

\[
V_3(\mathbf p,\mathbf q)=\varepsilon,\qquad
V_3(\widetilde{\mathbf p},\widetilde{\mathbf q})
=\varepsilon(5-\varepsilon)/4,
\]

so their ratio is `4/(5-eps)<8/9`. Full homogenization is a different operation and is not a counterexample to H89.

Conditioning on an auxiliary experiment creates unequal-prior testing functionals

\[
D_t(P,Q)=\frac12\sum_x|(1+t)P(x)-(1-t)Q(x)|.
\]

Even though the induced prior tilts average to zero, the equal-prior pair theorem cannot simply be reused. **The formulas were rechecked on exact rational examples.** [N3, §5]

### 9.7 The unrefined moment certificate can miss enough information to fail H89

At baseline `p=(2/5,1/10,1/400)` in direction `v=(0,9/10,1/10)`, the October note computes

\[
V'_{\rm product}=3951/4000,\quad
V'_{\rm count}=11853/20000,\quad
V'_{\rm homogeneous}=110889/160000.
\]

All unrefined first-two-moment reserves vanish, and

\[
V'_{\rm count}/V'_{\rm homogeneous}=3512/4107<8/9,
\]

although the true product ratio exceeds one. A rare coordinate widens the likelihood support enough to make the coarse moment bound useless. Refinement restores information, but needs a quantitative global argument. [N5, §8; not freshly rerun here]

### 9.8 Common parts do not automatically retain strong negative dependence

The common mass of `Ber(2/3)^4` and `Ber(1/3)^4` has diagonal polynomial proportional to

\[
1+8z+24z^2+8z^3+z^4,
\]

which is not real-rooted and hence does not come from a real-stable generating polynomial. It is not strongly Rayleigh.

For an inhomogeneous example, `p=(9/10,3/5,3/5)` and `q=(1/10,2/5,2/5)` have a normalized common part with `Cov(X_2,X_3)=1/100>0`. Homogeneous common-mass theorems must not be extended indiscriminately. [N5, §5]

### 9.9 A universal parameter-independent homogenization kernel cannot exist

The all-success probability after a kernel from `Bin(m,p) x Bin(n,a)` is polynomial of degree at most `m` in `p`; the proposed homogeneous target all-success probability has degree `m+n`. Therefore no fixed kernel realizes this mapping for all parameters. Pair-dependent or restricted-family channels remain possible, but require an explicit construction. [N5; P1]

---

## 10. External tools and literature: what is useful, what is not yet transferred

**Kontorovich's first paper [P1].** The inspected public version proves the weaker block estimate `delta_N <= 2(delta_I+delta_J)` in Lemma 1.4 and a nonsharp positive homogenization comparison. It explicitly proposes SK and `8/9` as improvements. This is separate from the privately reported longer proof.

**Kontorovich's April paper [P2].** This gives a genuine general-space homogenization theorem with universal constant `c>0.1489`. It embeds pairs into positive measures on the half-log-likelihood axis, realizes product TV by a one-dimensional convolution functional, and compares heterogeneous convolution with convolution powers of the average measure. This makes likelihood-space investigation natural; it does not establish the Bernoulli `8/9` constant.

**Ouimet [P3].** The Bernoulli sample-mean moment log-convexity theorem conditions on a pooled count and uses a hypergeometric convex-order comparison. The relevant possible adaptation is the conditioning/telescoping architecture. An overlap minimum with a moving likelihood threshold is not automatically covered by a moment theorem.

**Gonçalves–Madrid–Ramos [P4].** Convex order for products of block averages and integer partitions is structurally relevant. The earlier audit warns that the averaging matrix depends on the input values; applying it separately to two likelihood arrays does not yield a common overlap-preserving matrix. Treat this as a lead, not a completed reduction. [N1]

**Pinelis [P5].** Fixed-mean binomial tail comparisons are useful outside a narrow threshold region. They do not directly compare the two moving tails at the unresolved likelihood crossing. [N1]

**OpenAI mathematical collection [N1, N5; P6].** The prior notes identify Family 119, *Sharp binary-information contraction on the discrete cube*, as a methodological lead: small-support optimization, a retained reserve, a global supporting inequality, and common-output thinning. No result from this family is being assumed as a black box for SK or H89.

The prior source audit records these cautions:

- `HoneycombChords/BetaKernel.lean` studies `cosh(sqrt(bx))`, not beta densities. A matching name is not a theorem transfer.
- Newton-kernel total-nonnegativity tools need an actual representation of the present kernel before they apply.
- Strong-Rayleigh response theorems require stability, which common parts may lack.
- Quadratic-signature/Lorentzian tools support the valid homogeneous common-mass theorem, subject to its amplitude normalization.

The recorded OpenAI repository snapshot is `adc7f1241b42e322a6451854ab7e4b4c146bf78a`, inspected in the 7 October working note. That source audit did not claim a transitive Lean build. The collection itself was not freshly re-audited for this handoff. [N5]

---

## 11. Numerical evidence and reproducibility boundaries

The 10 October note reports approximately **3.15 million** random/boundary-biased ordered tests of ADJ, with no resolved violation, and **1.65 million** generated source-tie configurations for CURV, with `n` up to `1000`. Of the latter, **269,459** had an unmatched active target rank and endpoints deemed numerically safe; none had negative normalized curvature. These are reported diagnostics, not rerun or independently certified here. Near-degenerate and tied cases require higher precision or exact limiting calculations. [N1, §7]

The older notes report exact rational diagnostic suites for the two-coordinate formulas, order cancellation, dimension-three certificates, and the moment/refinement calculations. Their numerical counts and tested claims are recorded in the notes; no full historical rerun was performed for this handoff. [N3–N5]

**Fresh checks performed while preparing this file:** the variance-interpolation counterexample, the likelihood-threshold/erasure obstruction, the random-label overlap failure, the arbitrary-sample-size mixture-TV counterexample, the interior-type row-shape example, and rational instances of the two-coordinate sharpness and contextual pair-homogenization formulas. The self-contained code in Appendix A passed using exact `Fraction` arithmetic.

When testing new assertions, compute TV from the mass functions as an independent check on active-threshold formulas. Verify both adjacent ranks at ties. Do not silently equate count TV with product TV, and do not treat a tiny floating-point negative slack as decisive without rechecking it.

---

## 12. Recommended continuation, in order

### A. Audit and attack the unequal-singleton curvature problem

Use the explicit source-tie parametrization, not unconstrained `(p,q)` samples. Start with XS under the active-target inequalities. If XS is false, test CURV directly before abandoning the route: XS is stronger than the required along-curve statement. The existing target-tie theorem and maximum principle provide a complete conditional route from CURV to singleton SK.

A finite, concrete fallback is the `4+1`, rank-two positional inequality and its reflection. The rational tie parametrization in §6 may allow exact cellwise polynomial certificates. Preserve positional information rather than maximizing beta interval mass over all possible centers.

### B. Preserve exact block overlap

For the full problem, investigate TB or CSL rather than assuming singleton induction is enough. CSL has an explicit two-point-law reduction; TB retains the source ranks which could survive a two-block gluing argument. Test the first genuinely new `3+2` split, and separately analyze tied-block families.

A promising label-randomization argument must quantify overlap gained on forgetting labels, since the simple expectation of product overlaps is too small.

### C. For H89, retain the likelihood experiment or a quantified refinement of it

The exact dimension-two mean-dependent theorem should be the benchmark for any proposed general formula. Preserve the distinction between infinitesimal and finite-gap statements. In higher dimensions, the MOM hierarchy and geometric-bridge covariance identity give concrete quantities to track, but the rare-coordinate example shows that coarse two-moment control alone is insufficient.

The first unrestricted dimensional problem is now `n=4`; configurations with at most three changing coordinates are already covered by §7.4. Any induction must account for unequal priors introduced by the remaining coordinates, and must survive the contextual pair-homogenization counterexample.

### D. Keep the proof ledger explicit

For each new claim, record its exact quantifiers, rank-activity assumptions, boundary extensions, logical dependencies, and whether it is proved, conditional, numerical, or refuted. Independently audit a completed analytic argument before promoting it into the main manuscript or formalization.

---

## 13. Scope boundaries and source manifest

The related Poisson–binomial fixed-gap/central-benchmark program is distinct from both SK and H89. Its project repository is `long-mathematics/poisson-binomial-comparison`. Do not use remembered `T(p,q)` or `B_n(Delta)` notation without checking that project's definitions, parity restrictions, and normalization. This handoff does not re-audit its principal theorem or claim a new implication between the three programs.

### Project notes inspected for this handoff

These exact filenames were found in the user's file library. They are **source locators**, not a claim that copies accompany this Markdown file. Search by filename in a subsequent context.

| Label | Source | Main content used |
|---|---|---|
| N1 | `kontorovich_dilution_and_ties_20261010.tex` (10 October 2026; matching PDF also located) | Arbitrary-offset dilution, target ties, maximum principle, source-tie curvature, XS, ADJ, TB, numerical evidence. |
| N2 | `kontorovich_sample_size_csl.tex` (24 September 2026; matching PDF also located) | SSR, normalized profile majorization, CSL formulation, mixture-TV and row-shape obstructions. |
| N3 | `eight_ninths_reductions.tex` (12 September 2026) | Order cancellation, sharp dimension-two bound, exact fixed-means minimum, contextual induction obstruction. |
| N4 | `three_coordinate_9_10.tex` (27 September 2026) | Complete dimension-three finite-gap theorem, signed midpoint calculus, endpoint tests, formerly conditional sparse corollary. |
| N5 | `poisson_binomial_research_20261007.tex` (7 October 2026; matching PDF also located) | `3+1`, positional reserve, moment certificate, geometric bridge, Lorentzian common masses, failed approaches, prior source audit. |
| N6 | `kontorovich_extreme_rank_singleton.tex` (24 September 2026; relevant exact-reserve section retrieved) | Extreme-rank and positional-reserve history. |

The substantial `.tex` sources N1–N4 were read directly; the relevant sections of N5 and N6 were inspected. This was a consolidation, not a complete independent reproof of all source claims.

Other named historical sources, **not freshly inspected here**, include `kontorovich_2plus2_working_note.tex`, `infinitesimal_homogenization.tex`, and `endpoint_tv_geodesics.tex`. Their existence as cited prior notes must not be confused with fresh verification of their full contents.

### Public references and retrieval status

**[P1]** Aryeh Kontorovich, *TV homogenization inequalities*, arXiv:2601.04079v3, 25 February 2026. Abstract/version history and HTML inspected on 10 October 2026.  
<https://arxiv.org/abs/2601.04079>  
<https://arxiv.org/html/2601.04079v3>

**[P2]** Aryeh Kontorovich, *A homogenization principle for total variation*, arXiv:2604.03882v1, 4 April 2026. Abstract/version history and relevant HTML statements inspected on 10 October 2026.  
<https://arxiv.org/abs/2604.03882>  
<https://arxiv.org/html/2604.03882v1>

**[P3]** Frédéric Ouimet, *On a conjecture of Lamkin and Tkocz: Log-convexity of moments of Bernoulli sample means*, arXiv:2607.10545v2, revised 21 August 2026. Abstract/version history checked; detailed transfer assessment comes from N1.  
<https://arxiv.org/abs/2607.10545>

**[P4]** Felipe Gonçalves, José Madrid, Antonio Pedro Ramos, *Convex order, log-convexity and moments of averages of random variables*, arXiv:2608.00813v1, 1 August 2026. Abstract/version history checked; detailed transfer assessment comes from N1.  
<https://arxiv.org/abs/2608.00813>

**[P5]** Iosif Pinelis, *Monotonicity properties of the Poisson approximation to the binomial distribution*, arXiv:2008.01125 (2020). Abstract page checked; applicability assessment comes from N1.  
<https://arxiv.org/abs/2008.01125>

**[P6]** OpenAI mathematical collection: user-supplied index, with Family 119 identified in N1/N5. References preserved from those notes, not a fresh collection audit.  
<https://kisonecat.github.io/openai-math/index.html>  
<https://kisonecat.github.io/openai-math/theoretical-computer-science.html>  
<https://github.com/openai/math>

Project repository locator, preserved from N5; its current tree was not inspected in this handoff:  
<https://github.com/long-mathematics/poisson-binomial-comparison>

---

## Appendix A. Exact regression checks

This is a newly assembled diagnostic script for the explicit examples in §9 and the sharpness formulas. It is not the historical large-scale test suite and does not certify a universally quantified conjecture. Save it as a Python file and run with the standard library. Expected output: `All exact regression checks passed.`

```python
"""Exact diagnostics for the Kontorovich handoff; not universal proofs."""
from fractions import Fraction as F
from itertools import product
from math import comb


def binomial(n, p):
    if n < 0 or not 0 <= p <= 1:
        raise ValueError('Invalid binomial parameters')
    return [F(comb(n, j)) * p**j * (1-p)**(n-j) for j in range(n+1)]


def tv(p, q):
    if len(p) != len(q):
        raise ValueError('Mass vectors must have the same length')
    return sum((abs(a-b) for a,b in zip(p,q)), F(0))/2


def bernoulli_product(params):
    masses = []
    for bits in product((0,1), repeat=len(params)):
        mass = F(1)
        for bit, p in zip(bits,params):
            mass *= p if bit else 1-p
        masses.append(mass)
    return masses


def convolve(p, q):
    out = [F(0)] * (len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += a*b
    return out


def stop_loss(p, q, t):
    return sum((max(a-t*b,F(0)) for a,b in zip(p,q)), F(0))


def run():
    # Failure of the variance interpolation proposed in the preceding chat.
    jlaw = {2:F(3,4), 6:F(1,4)}
    mean = sum(j*w for j,w in jlaw.items())
    var = sum((j-mean)**2*w for j,w in jlaw.items())
    gap = sum(w*(int(6-j >= 3)-int(j >= 3)) for j,w in jlaw.items())
    assert mean == 3 and var == 3 and abs(gap) == F(1,2)
    assert abs(gap) > var/9

    # Failure of positive-retention erasure / all-threshold domination.
    p = bernoulli_product([F(1,10),F(9,10)])
    q = bernoulli_product([F(1,5),F(2,5)])
    hp = bernoulli_product([F(1,2)]*2)
    hq = bernoulli_product([F(3,10)]*2)
    assert max(a/b for a,b in zip(p,q)) == F(81,32)
    assert max(a/b for a,b in zip(hp,hq)) == F(25,9)
    assert stop_loss(p,q,F(13,5)) == 0
    assert stop_loss(hp,hq,F(13,5)) == F(2,125)

    # Failure of the random-label product-overlap lower bound.
    ov = [1-tv(binomial(j,F(3,5)),binomial(j,F(2,5))) for j in range(5)]
    averaged = sum(F(comb(4,j),16)*ov[j]*ov[4-j] for j in range(5))
    assert averaged == F(381,625) < ov[2]**2 == F(16,25)

    # Random sample size: fixed-tail control does NOT imply mixture-TV control.
    p_mix = [F(0)]*8
    q_mix = [F(0)]*8
    for j,w in {1:F(5,6),7:F(1,6)}.items():
        for k,z in enumerate(binomial(j,F(2,3))): p_mix[k] += w*z
        for k,z in enumerate(binomial(j,F(1,3))): q_mix[k] += w*z
    assert tv(p_mix,q_mix) == F(2320,6561) > F(1,3)
    assert max(sum(p_mix[r:])-sum(q_mix[r:]) for r in range(9)) == F(1886,6561)

    # Two-coordinate sharpness and failure of pairwise homogenization in context.
    for eps in [F(1,100),F(1,10),F(1,4)]:
        ps = [F(1),F(1,2)+eps]
        qs = [1-2*eps,F(1,2)]
        assert tv(bernoulli_product(ps),bernoulli_product(qs)) == 2*eps
        assert tv(binomial(2,sum(ps)/2),binomial(2,sum(qs)/2)) == F(9,4)*eps-F(3,4)*eps**2
        p3 = [F(1),F(0),eps]
        q3 = [1-eps,F(0),F(0)]
        pt = [F(1,2),F(1,2),eps]
        qt = [(1-eps)/2,(1-eps)/2,F(0)]
        assert tv(bernoulli_product(p3),bernoulli_product(q3)) == eps
        assert tv(bernoulli_product(pt),bernoulli_product(qt)) == eps*(5-eps)/4

    # A common interior type invalidates the old increment-shape extension.
    row=[]
    for j in range(5):
        p=convolve(binomial(j,F(9,10)),binomial(4-j,F(1,2)))
        q=convolve(binomial(j,F(2,5)),binomial(4-j,F(1,2)))
        row.append(sum(p[1:])-sum(q[1:]))
    assert row == [F(0),F(1,16),F(7,80),F(43,400),F(259,2000)]
    increments = [row[j+1]-row[j] for j in range(4)]
    assert increments == [F(1,16),F(1,40),F(1,50),F(11,500)]
    print('All exact regression checks passed.')


if __name__ == '__main__':
    run()
```

## Appendix B. Suggested opening instruction for the next AI context

> Continue from this handoff. First distinguish working-proof results from conjectures and verify the precise source statements you intend to use. Prioritize the unequal-singleton source-tie curvature problem (CURV), testing its stronger cross-support candidate (XS) under the actual target-activity constraints. Preserve the independent two-block obligation: singleton induction loses exact block overlap. For the 8/9 problem, use the proved dimension-two mean-dependent refinement and dimension-three 9/10 theorem, including the now-available sparse higher-dimensional consequence of dilution. Any new general inequality must survive the exact obstructions in §9. Do not claim a complete proof from a numerical search, a likelihood-cell interior calculation, an unverified private proof report, or a formalization of a different kernel.
