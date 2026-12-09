## A first result: the extremizer theorem needs a stronger formulation

The Boolean pivotal-extremizer conjecture remains plausible, but the MDS-style proof cannot simply assert that pushing one bias to the boundary decreases the objective at fixed mean.

In fact, I found an **exact rational counterexample to that stronger fixed-mean assertion**.

Recall

$$
\Phi(r)=\max_{f\text{ monotone}}\min_i I_i^r(f)
=\min_{w\in\Delta_n}\mathcal L_r(w).
$$

Take $n=3$ and

$$
r=\left(\frac15,\frac7{20},\frac7{20}\right),
\qquad \bar r=\frac3{10}.
$$

Then

$$
\boxed{\Phi(r)=\frac{338}{695}\approx0.486330935
<\frac{49}{100}
=\Phi\left(\frac3{10},\frac3{10},\frac3{10}\right).}
$$

This equality has an elementary primal–dual certificate.

For the minimizing perturbation, take

$$
w=\left(\frac{48}{139},\frac{91}{278},\frac{91}{278}\right).
$$

The signed product derivative is negative at $000$, zero at $001,010$, and positive at every other configuration. Direct summation gives

$$
\mathcal L_r(w)=\frac{338}{695}.
$$

For the matching monotone decision rule, set $f(000)=0$, $f(001)=f(010)=239/278$, and $f=1$ at the remaining five configurations. Its three pivotal influences are all $338/695$.

Thus minimax duality certifies the exact value.

At the same mean, the more extreme profile

$$
r'=\left(0,\frac9{20},\frac9{20}\right)
$$

has

$$
\Phi(r')=\frac{121}{238}\approx0.508403361,
$$

which is larger than both of the preceding values.

**Consequence:** the correct global theorem cannot follow from a general rule that $\Phi$ decreases under spreading biases or moving them toward zero and one at fixed mean.

We must exploit the *normalized* objective

$$
\frac{\Phi(r)}{b_{n-1}(\bar r)}
$$

and allow interior one-outlier configurations during the reduction. The claim that the ultimate global minimum occurs at a deterministic outlier remains open.

## A substantial positive result: the exact Boolean pivotal-extremizer theorem in the sparse regime

The counterexample above led to a better argument. In fact, we can prove the full proposed extremizer classification whenever the total baseline mean is at most one.

**Theorem (sparse Boolean pivotal-extremizers).** Let $n\ge2$, and let

$$
r\in[0,1]^n,\qquad S=\sum_{i=1}^n r_i\le1.
$$

Then

$$
\boxed{
\frac{\Phi(r)}{b_{n-1}(\bar r)}\ge C_n,
}
$$

where

$$
\boxed{
C_n=\min_{0<t<1/(n-1)}
\frac{(1-t)^{n-1}}
{(1-(n-1)t^2)
(1-\frac{n-1}{n}t)^{n-1}}.
}
$$

Equality is achieved by

$$
r=(0,t_n,\ldots,t_n),
$$

where $t_n$ is the unique minimizing parameter.

By complementation, the same conclusion holds whenever $S\ge n-1$.

### Proof, step 1: an exact formula for arbitrary sparse bias profiles

Permute the coordinates so that

$$
a=r_1=\min_i r_i,\qquad r_j\ge a.
$$

Assume temporarily that all $r_i<1$, and put

$$
T=\prod_i(1-r_i),\qquad
D=(1-a)-\sum_{j=2}^n r_j(r_j-a).
$$

Because $S\le1$, we have $D>0$ except for boundary degeneracies handled by continuity.

I claim the following **exact formula**:

$$
\boxed{
\Phi(r)=\frac{T}{D}
=
\frac{(1-a)\prod_{j=2}^n(1-r_j)}
{(1-a)-\sum_{j=2}^n r_j(r_j-a)}.
}
\tag{3}
$$

To prove the upper bound, choose perturbation weights

$$
w_1=\frac{(1-a)(1-S+a)}D,
\qquad
w_j=\frac{r_j(1-r_j)}D\quad(j\ge2).
$$

They are nonnegative and sum to one.

The derivative signed measure has likelihood score

$$
H(x)=
\sum_i\frac{w_i(x_i-r_i)}{r_i(1-r_i)}
$$

when the biases are interior. With the above weights, its sign is negative at the all-zero configuration, zero at the singleton configurations $e_2,\ldots,e_n$, and nonnegative elsewhere, because $S\le1$.

Thus its positive mass equals the absolute mass at zero, namely

$$
T\sum_i\frac{w_i}{1-r_i}
=\frac TD.
$$

The identity extends to zero biases using the polynomial expression for the derivative.

For the matching lower bound, construct a randomized monotone function $f$ as follows: set $f(0)=0$, $f(e_1)=1$, and $f(x)=1$ whenever $x$ has at least two ones. For $j\ge2$, choose

$$
f(e_j)=1-\frac{(1-r_j)(r_j-a)}D.
$$

The conditions $S\le1$ and $r_j\ge a$ ensure that these values lie in $[0,1]$.

Substitution into the biased pivotal-influence formulas gives

$$
\boxed{
I_1^r(f)=\cdots=I_n^r(f)=\frac TD.
}
$$

The minimax identity therefore proves (3).

This is an explicit primal–dual certificate for **every sparse baseline profile**, not only the proposed one-outlier family.

### Proof, step 2: smoothing all nonminimal coordinates

Fix $a=\min r_i$ and the sum $S$.

Consider two coordinates $b,c$ other than the chosen minimum. Write

$$
b=m+d,\qquad c=m-d.
$$

Holding the other coordinates fixed, formula (3) has the form

$$
\Phi(r)=K_0\frac{(1-m)^2-d^2}{K_1-2d^2},
$$

with $K_0>0$ independent of $d$.

Differentiating with respect to $d^2$,

$$
\frac{d}{d(d^2)}
\frac{(1-m)^2-d^2}{K_1-2d^2}
=
\frac{2(1-m)^2-K_1}{(K_1-2d^2)^2}.
$$

A calculation using $S\le1$ gives

$$
2(1-m)^2-K_1
\ge
(1-2m)(1-2m+a)\ge0.
$$

Hence replacing $b,c$ by their arithmetic mean cannot increase $\Phi$.

Iterating pairwise averaging shows that, for fixed $a,S$,

$$
\boxed{
\Phi(r)\ge\Phi(a,t,\ldots,t),
\qquad t=\frac{S-a}{n-1}.
}
\tag{4}
$$

This is precisely the kind of smoothing rigidity we sought from the MDS proof—but it applies to the coordinates *other than* the smallest bias.

### Proof, step 3: move the exceptional coordinate to zero

Put $k=n-1$. For the two-level profile,

$$
\Phi(a,t,\ldots,t)
=
\frac{(1-t)^k}
{1-\frac{kt(t-a)}{1-a}}.
$$

Since $S=a+kt\le1$, the binomial mode is zero, so

$$
b_k(\bar r)=
\left(1-\frac{a+kt}{k+1}\right)^k.
$$

Let $R(a,t)$ denote the ratio. Direct logarithmic differentiation gives

$$
\frac{\partial}{\partial a}\log R(a,t)
=
\frac{k}{k+1-a-kt}
-
\frac{kt(1-t)}
{(1-a)^2\left(1-\frac{kt(t-a)}{1-a}\right)}.
$$

The numerator governing its sign simplifies exactly to

$$
\boxed{
a(1-a)(t-a)
+
(1-a-kt)\left[(1-t)^2+(1-a)(t-a)\right].
}
$$

Every term is nonnegative because

$$
0\le a\le t,\qquad a+kt\le1.
$$

Therefore

$$
\frac{\partial}{\partial a}R(a,t)\ge0.
$$

For fixed $t$, pushing the exceptional coordinate toward zero cannot increase the normalized objective:

$$
R(a,t)\ge R(0,t).
$$

Combining this with (4) establishes

$$
\frac{\Phi(r)}{b_{n-1}(\bar r)}
\ge
R(0,t)\ge C_n.
$$

The explicit one-outlier primal–dual certificate realizes equality at $t=t_n$. This proves the theorem. $\square$

**This is a genuine global extremizer theorem on the entire sparse region $S\le1$.** It also proves the same theorem on the reflected region $S\ge n-1$. The unresolved region is

$$
\boxed{1<S<n-1.}
$$

## The full Boolean theorem also follows in dimension three

We can close the remaining middle-mean regime for $n=3$ with a surprisingly simple construction involving majority voting and dictators.

**Theorem (complete three-coordinate pivotal-extremizer theorem).** For every $r\in[0,1]^3$,

$$
\boxed{
\Phi(r)\ge C_3\,b_2(\bar r),
}
$$

where

$$
C_3=\min_{0<t<1/2}
\frac{(1-t)^2}{(1-2t^2)(1-\frac23t)^2}
\approx0.9249523465.
$$

Equality is achieved, up to permutation and bit complementation, by

$$
r=(0,t_3,t_3),
$$

where $t_3\approx0.228155493$.

### Proof of the remaining middle regime

The sparse theorem already handles $S\le1$, and complementation handles $S\ge2$. Suppose

$$
1\le S=r_1+r_2+r_3\le2,
\qquad s=S/3.
$$

Here the binomial modal mass is

$$
b=b_2(s)=2s(1-s).
$$

Let $M_i$ be coordinate $i$'s pivotal influence for the majority function:

$$
M_i=r_j(1-r_k)+r_k(1-r_j),
\qquad\{i,j,k\}=\{1,2,3\}.
$$

Set $M_*=\max_iM_i$, and define

$$
\lambda=\frac1{1+3M_*-\sum_iM_i},
\qquad
d_i=\lambda(M_*-M_i).
$$

The randomized monotone function

$$
f(x)=\lambda\mathbf1_{\{x_1+x_2+x_3\ge2\}}
+\sum_{i=1}^3d_i x_i
$$

is a convex combination of majority and dictator functions.

Its pivotal influences are exactly equal:

$$
\boxed{
I_i^r(f)=\lambda M_i+d_i
=\frac{M_*}{1+3M_*-\sum_jM_j}
=:\gamma.
}
$$

We will prove the stronger bound

$$
\boxed{\gamma\ge\frac{24}{25}b.}
\tag{5}
$$

Let

$$
V=\sum_i(r_i-s)^2,\qquad z_i=r_i-s.
$$

Elementary expansion gives

$$
\sum_i M_i=3b+V
$$

and

$$
M_i=b+(2s-1)z_i+V-2z_i^2.
$$

Because $\sum z_i=0$,

$$
|z_i|\le\sqrt{\frac{2V}{3}}.
$$

It follows that

$$
0\le h:=M_*-b
\le |2s-1|\sqrt{\frac{2V}{3}}+V.
$$

Write $c=24/25$. The inequality $\gamma\ge cb$ is equivalent to

$$
(1-c)b-(3cb-1)h+cbV\ge0.
$$

The preceding bound for $h$ shows that the left side is at least

$$
(1-c)b
-
(3cb-1)|2s-1|\sqrt{\frac{2V}{3}}
+
(1-2cb)V.
$$

This quadratic expression in $\sqrt V$ is nonnegative provided

$$
6(1-c)b(1-2cb)
\ge(3cb-1)^2(2s-1)^2.
$$

Set $y=(2s-1)^2\in[0,1/9]$, so $b=(1-y)/2$. The difference between the two sides is exactly

$$
\frac{3-52y+720y^2-1296y^3}{625}.
$$

Since $y\le1/9$, it is bounded below by

$$
\frac{3-52y+576y^2}{625}>0.
$$

Thus (5) holds.

Finally,

$$
\frac{24}{25}>C_3,
$$

as already follows from evaluating the defining expression at $t=1/4$, which gives $C_3\le162/175$.

Therefore the middle regime satisfies a strict inequality stronger than the desired one, while the sparse and dense regimes have the claimed sharp constant. This proves the three-dimensional theorem. $\square$

We have therefore proved the proposed exact Boolean pivotal-extremizer theorem for **$n=2$ and $n=3$**, and for every $n$ in the sparse and dense baseline regimes.
