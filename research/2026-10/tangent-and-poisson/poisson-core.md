# Endpoints of the one-core Poisson problem

## 1. Viability of the Poisson-core conjecture

The proposed inequality (P) survives an initial numerical check, but there is a crucial distinction between its **mathematical validity** and its ability to prove the large-dimensional $8/9$ conjecture.

For one Bernoulli core, let

$$
X\sim\operatorname{Ber}(a),\qquad N\sim\operatorname{Poi}(\lambda)
$$

independently, and define

$$
Z=u\frac{X-a}{a(1-a)}
+(1-u)\frac{N-\lambda}{\lambda}.
$$

The conjecture is

$$
\boxed{
\frac12\mathbb E|Z|
\ge
\max_k e^{-(a+\lambda)}
\frac{(a+\lambda)^k}{k!}.
}
\tag{P1}
$$

I ran 3,000 randomized tests, including parameters close to $a=0,1$ and $\lambda=0$. The smallest observed ratio was approximately $1.00000016$. No counterexample appeared.

This is encouraging, but it is not a proof.

More importantly, **$P1) is not obviously the correct universal Poisson-core limit**. A cloud of Bernoulli coordinates approaching zero has a Poisson score of the displayed form only when its perturbation weights are appropriately distributed relative to its success probabilities. Arbitrary directions can produce a more complicated limiting experiment.

There is also a separate issue with the proposed compactness argument: a lower bound tending to $1$ in every limiting experiment does not automatically give a uniform finite-dimensional cutoff unless the convergence and normalization are controlled, especially when the mean gap tends to zero.

We should therefore first establish (P1) exactly, then derive the correct general core-and-cloud statement.

## 2. A rigorous endpoint case

We can prove (P1) when $u=0$.

For $N\sim\operatorname{Poi}(\lambda)$,

$$
\frac1{2\lambda}\mathbb E|N-\lambda|
=
\max_k\Pr(N=k).
\tag{1}
$$

Indeed, the positive and negative parts of $N-\lambda$ have equal expectations, and

$$
\mathbb E(N-\lambda)_+
=
\lambda\Pr(N=\lfloor\lambda\rfloor).
$$

Now Poisson convolution gives

$$
\operatorname{Poi}(\lambda+a)
=
\operatorname{Poi}(\lambda)*\operatorname{Poi}(a).
$$

Convolution with a probability distribution cannot increase the largest point mass. Therefore

$$
\max_k\Pr(\operatorname{Poi}(\lambda)=k)
\ge
\max_k\Pr(\operatorname{Poi}(\lambda+a)=k).
$$

This proves (P1) for $u=0$. For $u=1$, its left side equals $1$, so that endpoint is also immediate.

The unresolved part is the mixed region $0<u<1$.

## 3. A better formulation for proving (P1)

Define the signed measures

$$
\nu_B(x)=\frac12\frac{x-a}{a(1-a)}\Pr(X=x),
$$

and

$$
\nu_P(k)=\frac12\frac{k-\lambda}{\lambda}\Pr(N=k).
$$

The left side of (P1) is the total variation norm of the signed derivative measure

$$
u\,\nu_B\otimes P_N
+
(1-u)\,P_X\otimes\nu_P.
$$

This is exactly the tangent statistical experiment for a Bernoulli coordinate and a Poisson cloud.

By minimax, proving (P1) for every $u\in[0,1]$ is equivalent to finding one test $g(x,k)\in[-1,1]$ for which both pivotal derivatives satisfy

$$
I_B(g)\ge b(a+\lambda),
\qquad
I_P(g)\ge b(a+\lambda),
\tag{2}
$$

where

$$
b(s)=\max_j e^{-s}\frac{s^j}{j!}.
$$

This is a **two-component pivotal-balancing problem**.

It is a promising simplification: instead of optimizing over an arbitrary continuum of perturbation weights, we need one randomized test balancing two influences.

Moreover, because the Poisson score is increasing in $k$, the natural candidate tests are monotone thresholds on the state space

$$
\{0,1\}\times\mathbb Z_{\ge0},
$$

with fractional randomization at one or two boundary points.

This is the exact Poisson analogue of our one-anchor $C_k$ certificates.
