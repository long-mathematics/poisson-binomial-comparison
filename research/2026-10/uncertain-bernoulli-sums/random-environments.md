# Bernoulli parameters in a common random environment

### Proposition — Sharp comparison after randomizing the parameter vectors

Let $0\leq\Delta\leq1$. Suppose a random environment $Z$ selects parameter vectors $p(Z)\geq q(Z)$, satisfying

$$
\sum_i(p_i(Z)-q_i(Z))=\Delta
$$

for every realization of $Z$.

Conditional on $Z$, let $X$ and $Y$ have the corresponding independent Bernoulli product laws. Unconditionally, they are mixtures of product distributions.

Then the exact minimum, over all such random environments, is

$$
\boxed{
\inf\max_{1\leq k\leq n}
\left[\Pr(|X|\geq k)-\Pr(|Y|\geq k)\right]
=\frac{\Delta}{n}.
}
$$

The same minimum holds for the total variation between the unconditional laws of the full vectors $X$ and $Y$.

**Proof.** The lower bound follows immediately from the tail-sum identity:

$$
\sum_{k=1}^n
\left[\Pr(|X|\geq k)-\Pr(|Y|\geq k)\right]=\Delta.
$$

For equality, choose $K$ uniformly from $\{1,\ldots,n\}$. Conditional on $K=k$, set

$$
q=(\underbrace{1,\ldots,1}_{k-1},0,\ldots,0)
$$

and take $p$ equal to $q$, except that its $k$\-th coordinate equals $\Delta$.

Then

$$
|Y|=K-1,\qquad |X|=K-1+\operatorname{Ber}(\Delta).
$$

Consequently, for every threshold $j$,

$$
\Pr(|X|\geq j)-\Pr(|Y|\geq j)=\frac{\Delta}{n}.
$$

Moreover, writing $e^{(j)}$ for the binary vector with its first $j$ coordinates equal to one, the full product-space laws satisfy

$$
\mathcal L(X)-\mathcal L(Y)
=
\frac{\Delta}{n}
\left(\delta_{e^{(n)}}-\delta_{e^{(0)}}\right).
$$

Their total variation is therefore exactly $\Delta/n$. $\square$

For example, when $n=3$ and $\Delta=1$, the randomized minimum is $1/3$, whereas our independent-product theorem gives

$$
\mathcal B_3(1)
=\frac29\left(1+\sqrt{\frac{11}{12}}\right)
\approx0.435.
$$

This proves that our exact constant does **not** survive arbitrary common-environment randomization, even when the coordinatewise ordering and total gap hold in every environment.

It identifies a precise boundary for possible sublinear-expectation extensions. To retain our sharp constant, some additional independence or structural restriction is indispensable.

## 3. Quantitative rigidity: a genuine strengthening of our theorem

Our equality classification has a consequence that is not included in the present manuscript.

### Theorem — Power-law stability of Poisson–binomial minimizers

Fix $n\geq3$ and $0<\varepsilon<n/2$.

Let $\mathcal E_n(\Delta)$ denote the exact set of homogeneous minimizers classified in our theorem: one pair for even $n$, and two reflected pairs for odd $n$.

Then there exist constants $C_{n,\varepsilon}>0$ and $\theta_{n,\varepsilon}>0$ such that, whenever

$$
p\geq q,\qquad
\varepsilon\leq\Delta=\sum_i(p_i-q_i)\leq n-\varepsilon,
$$

we have

$$
\boxed{
\operatorname{dist}\big((p,q),\mathcal E_n(\Delta)\big)
\leq
C_{n,\varepsilon}
\left[T(p,q)-\mathcal B_n(\Delta)\right]^{\theta_{n,\varepsilon}}.
}
\tag{1}
$$

Distance is Euclidean distance in $\mathbb R^{2n}$.

This is an unconditional consequence of our theorem.

**Proof.** On the compact semialgebraic domain

$$
K=\{(p,q):p\geq q,\ \varepsilon\leq\Delta\leq n-\varepsilon\},
$$

the function

$$
F(p,q)=T(p,q)-\mathcal B_n(\Delta)
$$

is continuous, nonnegative, and semialgebraic.

Indeed, each tail difference is polynomial in the coordinates. The benchmark is also semialgebraic: in odd dimensions its defining switching parameters are uniquely characterized by polynomial equations and inequalities.

Our equality theorem identifies the zero set of $F$ exactly as the graph of the homogeneous minimizers.

The semialgebraic Łojasiewicz inequality therefore gives a power-law bound for distance to this zero set.

Finally, the homogeneous minimizing branches are continuously differentiable, with bounded derivatives on the compact gap interval. Thus distance to the entire zero set is comparable, up to a constant depending on $n,\varepsilon$, to distance from the minimizers at the specified value of $\Delta$. This proves (1). $\square$

Since product total variation dominates $T$, the same conclusion holds with the excess product total variation in place of the excess $T-\mathcal B_n(\Delta)$.

This is a useful strengthening:

**Not only are the homogeneous configurations the unique minimizers, but every sufficiently good near-minimizer must be quantitatively close to one of them.**

The limitation is that this argument does not produce a sharp exponent or practical constants.
