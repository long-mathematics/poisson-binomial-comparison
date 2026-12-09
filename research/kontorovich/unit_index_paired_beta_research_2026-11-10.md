# Unit-index aligned stratum: contact elimination and paired beta-tail proposal

Research note, 10 November 2026. Status: exact reduction proved; positivity conjectures not proved. This note is intended as a supplement to the 55-page *A Sharp Pooling Inequality for Binomial Overlap: A Streamlined, Self-Contained Computer-Assisted Proof* and our singleton amalgamation manuscript, not as a replacement of their established conclusions.

## 1. Coordinates

Let `m=r+g`, `ell=s+j`, `n=m+ell`, `t=r+s`, `k=t-1`, with `min(r,g)=1`, `s>=2`, `j>=1`. Write a first-block **actual rank-r tie** as `A=r-x`, `B=r+y`, and put `C=s-e`, `D=s+z`, `U=A+C`, `V=B+D`, where `0<x`, `0<e`, `x+e<=1`. Assume the companion cut `s-1` and the pooled cut `k` are weakly active. Set

- `phi_{N,h}(w) = Bin(N-1,h)(w/N)`, the beta deletion density on `[0,N]`;
- `f_theta = theta phi_{m,r-1}+(1-theta)phi_{m,r}`;
- `gamma=phi_{ell,s-1}`, `chi=phi_{n,k}`;
- `O=Omega_m(A/m,B/m)=1-int_A^B phi_{m,r-1}`;
- `W=Omega_ell(C/ell,D/ell)=1-int_C^D gamma`;
- `xi=log O`, `alpha=dA/dxi>0`, `beta=-dB/dxi>0`.

For numerical work, the correct source-tie velocity formulas are

`y' = x(r+y)(g-y)/[y(r-x)(g+x)]`,

`alpha=O/[phi_{m,r-1}(A)+y' phi_{m,r-1}(B)]`, `beta=y' alpha`.

In particular, it is INCORRECT to replace the denominator by `phi(A)*(1+y')`; the two deletion densities at a rank-r tie are not equal in general.

## 2. Exact contact elimination

At a hypothetical positive local maximum, the necessary four endpoint contacts (paper's (2.6)) are

`chi(U)=W f_theta(A)=O gamma(C)`,

`chi(V)=W f_theta(B)=O gamma(D)`.

The actual source tie obeys `alpha f_theta(A)+beta f_theta(B)=O` for **every** theta. Multiplication by W and substitution yield the first key identity:

`(Q)       W = alpha gamma(C)+beta gamma(D).`

Since `W=1-int_C^D gamma`, this is equivalent to the two-sided tail-quadrature equation

`int_0^C gamma(v) dv + int_D^ell gamma(v) dv = alpha gamma(C)+beta gamma(D)`.

Similarly, the source tie satisfies this exact quadrature equation simultaneously for its two adjacent deletion densities, with the same alpha,beta. The two other contact equations may be kept in the form

`(Hc) chi(U)=O gamma(C),      chi(V)=O gamma(D)`.

Thus the four contacts become THREE scalar conditions `(Q),(Hc)` on the geometric variables x,e,z. The mixture theta can be reconstructed afterwards from `W f_theta(A)=chi(U)`, and needs to lie in [0,1]. This is an exact parameter reduction, not an exclusion of the contact locus. Numerical roots exist with both cuts genuinely active.

## 3. The paired beta Hessian identity

Define scores `p_U=chi'(U)/chi(U)`, `p_V=chi'(V)/chi(V)`, `q_C=gamma'(C)/gamma(C)`, `q_D=gamma'(D)/gamma(D)`. Put `J_theta=alpha^2 f_theta'(A)-beta^2 f_theta'(B)`. Restrict the Hessian of the supported defect `OW-e_{n,k}(U,V)` to the vector `(dot xi,dot C,dot D)=(1,alpha,-beta)`. Equations (2.7)--(2.8) of the paper give, at the contacts,

`Qdir=2OW+W J_theta+O[alpha^2 gamma'(C)-beta^2 gamma'(D)]-4[alpha^2 chi'(U)-beta^2 chi'(V)]`.

Using `(Q),(Hc)`, divide by OW:

`(PB) Qdir/(OW) = 2 + J_theta/O + [alpha^2 gamma(C)(q_C-4p_U)+beta^2 gamma(D)(4p_V-q_D)]/[alpha gamma(C)+beta gamma(D)].`

This formula is **exact** and has no unknown contact mixture in the beta term. The source term J_theta/O is affine in theta. The source paper's unit-index reciprocal-gap estimates show J_0>=0 and J_1>0 for unbalanced unit profiles (and J_0=J_1=0 for r=g=1); see its (12.2)--(12.5). Dropping J_theta is NOT valid as an inequality sufficient on the enlarged feasible region: the remaining bracket can be negative.

**Candidate stronger analytic target:** establish strict positivity of the right-hand side `(PB)` on the entire real, actual-tie, weakly active aligned region, for both theta endpoints. This is stronger than what is needed at contacts, but numerically appears to have useful slack. It involves one source tie and two beta endpoint scores, rather than the seven-dimensional cap in the certificate. Its positivity has not been proved here.

## 4. A more radical one-contact supporting-line lemma

Let `E=1-int_U^V chi = e_{n,k}(U,V)` and define the **pooled paired-Mills surplus**

`M(U,V)=E-alpha chi(U)-beta chi(V)`.

At all four endpoint contacts, `alpha chi(U)+beta chi(V)=OW` by `(Q),(Hc)`. Thus `M=E-OW`, the exact positive pooling slack needed to contradict a positive defect maximum.

**Conjectured one-contact paired beta supporting-line lemma (OC):** Under the actual source rank-r tie, `min(r,g)=1`, `x+e<=1`, and weak activity of the companion cut `s-1` and pooled cut `t-1`, the *single* condition

`chi(U) >= O gamma(C)`

implies

`E >= alpha chi(U)+beta chi(V)`.

If (OC) holds, the lower endpoint contact suffices to eliminate the entire unit-index aligned stratum, with no second contact, no Hessian and no computer certificate. This claim is a conjecture; it is false without the lower-contact assumption (numerical counterexamples below).

There is a useful exact monotonicity structure. For fixed first source tie and fixed U, with D varying (so V=B+D),

`dM/dD = -chi(V)[1+beta p_V]`.

Since the beta score `p_V` is strictly decreasing, `M` is decreasing then increasing, with at most one interior minimum, determined by `p_V=-1/beta`. Therefore (OC) reduces the *upper endpoint variation* to that candidate and the allowed boundary endpoints. Likewise, for fixed alpha,beta,V,

`partial M / partial U = chi(U)[1-alpha p_U]`.

In the aligned regime U in [t-1,t), one has `p_U <= 1/(g+j+1)`. An independent uniform bound `alpha<g+j+1` would make the lower-endpoint variation strictly monotone and potentially reduce (OC) to a low-dimensional boundary inequality.

The companion quadrature residual `T(D)=W-alpha gamma(C)-beta gamma(D)` has

`T'(D)=-gamma(D)[1+beta q_D]`.

As `q_D` strictly decreases, T also has at most one interior minimum and therefore at most two roots. Thus, for fixed source tie and C, the exact quadrature contact `(Q)` has at most two solutions in D. This is an unconditional, proved simplification of the contact locus.

## 5. Numerical diagnostics and warnings

- Independent scipy calculations found genuine approximate contact solutions (both cuts in their correct active intervals) for `(r,g,s,j)=(1,1,4,1)`, `(1,2,2,2)`, `(2,1,2,1)`, `(3,1,3,1)`. The normalized positive Hessian direction at these points is about 0.8811, 0.9933, 1.0217, 1.0369, respectively. The contact systems are therefore **not** vacuous.
- A random scan covering 72 profiles and 38,319 feasible configurations found 124 **negative** pooled-Mills surpluses M without the lower-contact restriction; every negative sample violated `chi(U)>=O gamma(C)`. This motivates (OC), but does not prove it.
- Penalized global optimization in ten representative profiles, enforcing the lower-contact inequality, found no violation of (OC). The smallest observed feasible surplus was approximately 0.0248 for `(r,g,s,j)=(1,1,2,1)`. There may be smaller values in untested parameter regions.
- A scan of a contact-free form of `(PB)` over 72 profiles found no violation. But the version that **drops the source-curvature term** can be negative (around -0.0123 at `(r,g,s,j)=(1,100,2,1)`). The source-curvature term restores a positive reserve in that example.
- All tests are diagnostics, not proof or exact certificate. Root solving and score evaluation used floating-point arithmetic; configurations near ties should be reconfirmed at higher precision before publication.

## 6. Suggested next attack

1. Prove or refute (OC) for the balanced unit source `(r,g)=(1,1)`. Then `O=alpha=beta=1-x` and the pooled Mills surplus is a polynomial in x,e,z for each integer companion profile. Start with `s=2,j=1`, where both deletion kernels are explicit low-degree polynomials.
2. Use the one-minimum-in-D property to reduce (OC) to the upper endpoint `D=min(D_s(C), D_t(U)-B)` or the score equation `p_V=-1/beta`. Attempt a lower-contact-based estimate in the remaining x,e variables.
3. If (OC) fails, target the strictly weaker contact-quadrature version: assume `(Q)` as well as `(Hc)` and prove `M>0`. Its contact manifold is only one-dimensional after imposing `(Q)` and the lower-contact equality, with at most two D branches per x,C.
4. In parallel, attack the positive Hessian target `(PB)` using the source unit-index pure-kernel decomposition. This remains a fallback if value comparison proves too strong.

## 7. Exact rational obstruction to dropping the lower contact

For `(r,g,s,j)=(1,1,2,1)` choose `x=1/20`, `e=13/15`, `z=13/20`. The source tie is exact because `A=19/20`, `B=21/20` in degree 2; here `O=alpha=beta=19/20`. The companion and pooled count endpoints are

`C=17/15`, `D=53/20`, `U=25/12`, `V=37/10`.

The companion cut `s-1=1` and pooled cut `t-1=2` satisfy their necessary upper-activity inequalities strictly:

`D^2(3-D)-C^2(3-C)=13013/216000 >0`,

`V^3(5-V)^2-U^3(5-U)^2=6750882907/777600000 >0`.

With `chi(v)=6v^2(5-v)^2/625`, direct rational integration gives

`E - (19/20)(chi(U)+chi(V)) = -17571455171/202500000000 <0`.

The lower-contact assumption fails by the exact amount

`chi(U)-(19/20)gamma(C) = -119441/1296000 <0`, with `gamma(C)=2C(3-C)/9`.

Thus an **unconditional** pooled paired-Mills inequality is mathematically false even in the smallest balanced example. Any structural proof using it must exploit the contact or an equivalent additional hypothesis.
