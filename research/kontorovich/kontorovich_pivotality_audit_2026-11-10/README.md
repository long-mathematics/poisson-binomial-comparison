# Kontorovich 8/9: channel reduction and pivotality audit

Research record dated 10 November 2026.

**Status:** This work does not prove or disprove the all-dimensional 8/9
homogenization conjecture. It proves an exact reduction of the proposed
channel-and-count test class, solves its two-coordinate pivotality problem,
and gives exact obstructions to two proposed ways of extending that proof.

## Notation and target

Let P_r be the product of Bernoulli laws with parameters r. For p >= q
coordinatewise, write

- V = TV(P_p,P_q),
- H = TV(Bin(n,mean(p)),Bin(n,mean(q))),
- D = max_i(p_i-q_i),
- r(t) = q+t(p-q), 0 <= t <= 1.

The target is V >= (8/9) H. The stronger additive conjecture is
H <= V + D/8. Neither is established here in arbitrary dimension.

If R is an active homogeneous count threshold, put

    beta = integral_0^1 b_(n-1,R-1)(mean(r(t))) dt.

Then H = beta sum_i(p_i-q_i). For a fixed test f taking values in [0,1], let

    I_i(f) = integral_0^1 E_(r_-i(t))[ f(1,X_-i)-f(0,X_-i) ] dt.

The fundamental theorem of calculus gives

    E_p f - E_q f = sum_i (p_i-q_i) I_i(f).

The sufficient pivotality assertion proposed earlier is

    E_n(p,q) := min_(0<=f<=1) sum_i [beta-I_i(f)]_+ <= 1/8.

The constant test bounds and finite-dimensional minimax give its exact dual

    E_n = max_(0<=lambda_i<=1)
          { beta sum_i lambda_i
            - (1/2) sum_x |integral_0^1 DP_(r(t))(x)[lambda] dt| }.

This is a sufficient strengthening, not a reformulation of H89.

## 1. Exact channel-and-count reduction

An increasing binary channel rho_i(x)=alpha_i+gamma_i x, where
alpha_i,gamma_i >= 0 and alpha_i+gamma_i <= 1, is a random deterministic map:

    constant 0 with probability 1-alpha_i-gamma_i;
    identity   with probability gamma_i;
    constant 1 with probability alpha_i.

Choosing these maps independently reproduces the product channel. Conditional
on the maps, a threshold on the output count is a threshold on the input count
on some subset I, shifted by the number of constant-one maps. Thresholds
outside the possible range give constant tests.

Consequently the convex hull of channel-and-count tests is exactly the convex
hull of subset-count threshold tests (including constants). In particular,

    W_n(p,q) := max_(nonempty I subset [n]) max_(1<=k<=|I|)
               [ Pr(S_(p_I)>=k) - Pr(S_(q_I)>=k) ]

is the largest testing advantage attainable by any such channel-and-count
test, even allowing external randomization. Hence V >= W_n. Independent
channel randomization cannot improve this linear testing objective.

There are sum_I |I| = n 2^(n-1) nonconstant tests. Their count laws can be
computed with O(n 2^n) arithmetic operations using a subset recurrence.

Randomization can still help the *nonlinear* pivotality-deficit objective.
Writing

    a_(I,k,i) = integral_0^1 Pr(S_(r_(I\{i})(t))=k-1) dt   for i in I,

and zero otherwise, its optimum over mixtures of subset tests is

    E_n^sub = max_(lambda in [0,1]^n)
              [ beta sum_i lambda_i - max_(I,k) sum_i lambda_i a_(I,k,i) ].

Thus E_n^sub <= 1/8 would prove the stronger statement H <= W_n + D/8,
which would prove H89. This all-dimensional inequality remains unproved.

The subset family is not all tests: for

    p=(19/20,9/20,9/20), q=(17/20,7/20,7/20),

exact enumeration gives V=687/4000 and W=327/2000, so W/V=218/229.
The optimal full test is x_1 AND (x_2 OR x_3).

## 2. Complete two-coordinate pivotality formula

For n=2, integrated coordinate derivatives depend only on the midpoint
r=(p+q)/2. After permutation and simultaneous complementation, write
r=(a,b), where a>=b and a+b>=1. Then beta=(a+b)/2.

Set t=(a-b)/(2a) and use

    f(x_1,x_2)=x_1 [t+(1-t)x_2].

This is a mixture of the first-coordinate test and AND. It has

    I_2=beta,
    I_1=1-beta(1-b)/a.

The deficit is

    E = (a-b)(a+b-1)/(2a).

For the dual certificate take lambda=(1,(1-b)/a). This belongs to [0,1]^2.
The signed derivative measure has total positive mass 1, so its dual value
is also E. Therefore this is the exact optimum over all tests and over the
restricted channel family:

    E_2 = E_2^sub = (a-b)(a+b-1)/(2a).

The bound is an explicit nonnegative decomposition:

    1/8-E_2 = [(1-a)(4a-1)+4(b-1/2)^2]/(8a) >= 0.

Equality requires a=1,b=1/2 in this canonical form. This proves the full
finite-gap two-coordinate pivotality statement, not only a tangent limit.

## 3. A finite-gap pivotality deficit need not be bounded by its midpoint value

Take

    q=(1,1,1/4), p=(1,1,1).

Then R=3, beta=37/48, and the integrated derivative matrix equals that at the
midpoint (1,1,5/8). The test

    f=x_1 x_2 (11/48+(37/48)x_3)

has influences (91/128,91/128,37/48). The dual vector
lambda=(1,1,3/4) has signed total-variation norm 2, proving

    E_3(p,q)=E_3^sub(p,q)=23/192.

At the midpoint tangent experiment the reference beta is instead 49/64.
Using f=x_1 x_2(15/64+(49/64)x_3) and the same dual vector proves

    E_3(r,r)=E_3^sub(r,r)=27/256.

The finite-gap value is larger by 11/768. Thus the direct reduction of the
finite-gap pivotality deficit to its midpoint tangent deficit is false.

## 4. The conditioning-closed extension is false

Consider r(t)=(1,1,t), and replace dt in both the influences and beta by

    dnu(t)=(3+14t)/10 dt.

This is a probability density, positive and affine (hence log-concave).
Its first two moments are 37/60 and 9/20. With R=3,

    beta_nu = integral ((2+t)/3)^2 dnu(t) = 83/108.

The test

    f=x_1 x_2 (25/108+(83/108)x_3)

has third influence beta_nu and first two influences 4571/6480. Its total
deficit is 409/3240. The dual vector lambda=(1,1,23/30) has signed
TV norm 2, so primal and dual match exactly:

    E_(3,nu)=E_(3,nu)^sub=409/3240=1/8+1/810.

This reweighting is genuinely induced by conditioning a fourth coordinate:
if r_4(t)=(3+14t)/17, conditioning on X_4=1 changes the uniform law of t to
nu. Thus the same 1/8 lemma cannot simply be reused in every conditional
branch. This does not refute the original uniform-path pivotality assertion,
and is not a counterexample to H89. An induction would require additional
quantitative bookkeeping.

## 5. Executed diagnostics

`exact_audit.py` uses only the Python standard library and Fraction arithmetic.
It verifies matching primal/dual certificates at 72 rational two-coordinate
midpoints, both three-coordinate examples, the affine-weight obstruction,
an independent channel-decomposition identity on all three-cube inputs, and
the strict subset-test example. All assertions passed.

`scan.py` evaluated both full and subset-mixture pivotality programs at 300
configurations in each dimension 2 through 8 (2,100 total: 1,400 finite-gap
pairs and 700 tangent configurations). No value above 1/8 was found. Gaussian
quadrature was chosen to integrate the polynomial entries exactly in exact
arithmetic; the actual implementation and LP solver use floating arithmetic.

`subset_scan.py` tested the finite subset-family inequality at 100 pairs per
dimension 2 through 14 and 50 pairs in dimension 16 (1,350 total). No
violation of H <= W+D/8 or W >= 8H/9 was found. These runs included deliberately
chosen near-extremal endpoint examples as well as random and boundary-biased
pairs. These are sampled diagnostics, not certified parameter coverings.

Additional optimization scripts investigate candidate extremizers. They are
heuristic searches, not global certificates. Some optimizer runs hit their
iteration limit, which is recorded in their result JSON files. No universal
conclusion follows from them.

## Reproduction

    python exact_audit.py
    python scan.py
    python subset_scan.py

The latter two need NumPy and SciPy; the audit does not. The recorded numerical
environment used NumPy 2.3.5 and SciPy 1.17.0. Limiting BLAS to one thread can
avoid unnecessary overhead for these small matrices.

## Literature check

Kontorovich, *TV homogenization inequalities*, arXiv:2601.04079v3 (25 February
2026), states the sharp conjecture. The newer *A local-to-global principle for
f-divergence homogenization*, arXiv:2610.31164v1 (22 October 2026), Theorem 2.1,
transfers the existence of a finite comparison constant; it explicitly does
not assert sharp dependence. It therefore does not turn the two-coordinate
8/9 theorem into the missing all-dimensional sharp result.
