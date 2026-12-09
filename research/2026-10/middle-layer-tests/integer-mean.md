## Theorem — integer-mean pivotal equalization

Let $n\ge2$, $r\in[0,1]^n$, and suppose

$$
\sum_{i=1}^n r_i=k,\qquad k\in\{1,\ldots,n-1\}.
$$

Write

$$
b_{n-1}(s)=\max_{0\le j\le n-1}
\binom{n-1}{j}s^j(1-s)^{n-1-j}.
$$

Then there exists $\theta\in[0,1]$ such that the randomized monotone function

$$
\boxed{
f_\theta(x)
=
\theta\,\mathbf1_{\{|x|\ge k\}}
+
(1-\theta)\,\mathbf1_{\{|x|\ge k+1\}}
}
$$

satisfies, for every coordinate $i$,

$$
\boxed{
I_i^r(f_\theta)\ge b_{n-1}(k/n).
}
\tag{1}
$$

Consequently,

$$
\boxed{
\Phi(r)\ge b_{n-1}(\bar r)
\qquad\text{whenever }\sum_i r_i\in\mathbb Z.
}
\tag{2}
$$

The constant $1$ is sharp, attained by the homogeneous profile $r_i=k/n$.

Here $\Phi$ optimizes over randomized monotone tests on the Boolean cube.

### Lemma 1 — a sharp two-atom concentration inequality

Let $Y$ be a sum of $m$ independent, not necessarily identically distributed Bernoulli random variables, and suppose

$$
k-1\le\mathbb EY\le k,
\qquad 1\le k\le m.
$$

Then

$$
\boxed{
\max\{\Pr(Y=k-1),\Pr(Y=k)\}
\ge
\binom m{k-1}
\left(\frac{k}{m+1}\right)^{k-1}
\left(1-\frac{k}{m+1}\right)^{m-k+1}.
}
\tag{3}
$$

*Proof.* Write $a_j=\Pr(Y=j)$. The boundary-degenerate cases are immediate, so assume $a_{k-1},a_k>0$.

Exponentially tilt the distribution:

$$
a_j(z)=\frac{a_jz^j}{\sum_\ell a_\ell z^\ell},
\qquad z>0.
$$

The tilted law remains Poisson–binomial, and its mean $\mu(z)$ increases with $z$.

Choose

$$
z_0=\frac{a_{k-1}}{a_k},
$$

so that $a_{k-1}(z_0)=a_k(z_0)=M_0$.

If $z_0\ge1$, the original maximum is $a_{k-1}$. Since

$$
\frac{d}{d\log z}\log a_{k-1}(z)=k-1-\mu(z)\le0
$$

for $1\le z\le z_0$, we have $a_{k-1}\ge M_0$.

If $z_0\le1$, the original maximum is $a_k$, and similarly

$$
\frac{d}{d\log z}\log a_k(z)=k-\mu(z)\ge0
$$

for $z_0\le z\le1$. Hence $a_k\ge M_0$.

It remains to bound $M_0$.

Put $t=k/(m+1)$. By Newton's inequalities, the sequence

$$
\frac{a_j(z_0)}{\binom mj}
$$

is log-concave. Since its two central probabilities are equal, its normalized successive ratio at $k-1,k$ equals $t/(1-t)$. Log-concavity then implies

$$
a_j(z_0)\le
M_0\frac{\binom mj}{\binom m{k-1}}
\left(\frac{t}{1-t}\right)^{j-k+1}
$$

for every $j$.

Summing over $j$ and using $\sum_j a_j(z_0)=1$ gives

$$
M_0\ge\binom m{k-1}t^{k-1}(1-t)^{m-k+1}.
$$

This proves (3). $\square$

### Lemma 2 — random deletion preserves the Poisson–binomial class

Let $X_i\sim\operatorname{Ber}(r_i)$ independently, and independently choose an index $I$ with arbitrary probabilities $w_i\ge0$, $\sum_iw_i=1$.

Define

$$
Y=\sum_{j\ne I}X_j.
$$

Then $Y$ has a Poisson–binomial distribution with $n-1$ Bernoulli factors.

*Proof.* Its probability generating polynomial is

$$
G(z)=
\sum_{i=1}^nw_i
\prod_{j\ne i}(1-r_j+r_jz).
$$

In the interior, put

$$
F(z)=\prod_j(1-r_j+r_jz).
$$

Then

$$
G(z)=F(z)\sum_i\frac{w_i}{1-r_i+r_iz}.
$$

The summands in the last expression are rational functions with real nonpositive poles and nonnegative residues. Between consecutive distinct poles, their sum is strictly decreasing from $+\infty$ to $-\infty$, yielding an interlacing real zero. Repeated poles contribute the corresponding common factors.

Thus all zeros of $G$ are real and nonpositive. Because $G$ has nonnegative coefficients and $G(1)=1$, it factors as the probability generating polynomial of $n-1$ Bernoulli variables.

Boundary parameters follow by approximation. $\square$

### Proof of the theorem

Fix any weights $w\in\Delta_n$. Apply Lemma 2 to the random-deletion variable $Y$.

Since $\sum_i r_i=k$,

$$
\mathbb EY
=
k-\sum_iw_ir_i
\in[k-1,k].
$$

Lemma 1, with $m=n-1$, therefore gives

$$
\max\{\Pr(Y=k-1),\Pr(Y=k)\}
\ge b_{n-1}(k/n).
$$

But

$$
\Pr(Y=j)=\sum_iw_i\Pr(S_{-i}=j),
$$

and the pivotal influences of the thresholds $\mathbf1_{\{|x|\ge k\}}$ and $\mathbf1_{\{|x|\ge k+1\}}$ are respectively

$$
\Pr(S_{-i}=k-1),\qquad \Pr(S_{-i}=k).
$$

Hence

$$
\min_{w\in\Delta_n}
\max_{\theta\in[0,1]}
\sum_iw_i I_i^r(f_\theta)
\ge b_{n-1}(k/n).
$$

The payoff is bilinear, so minimax interchanges the minimum and maximum. Therefore some common $\theta$ satisfies

$$
\min_i I_i^r(f_\theta)\ge b_{n-1}(k/n).
$$

That is exactly (1). $\square$

## A quantitative extension to noninteger means

The integer-mean theorem also gives a rigorous result on open neighborhoods of every middle Hamming layer.

**Corollary — stability near an integer mean.** Let $S=\sum_i r_i$, choose an integer $k\in\{1,\ldots,n-1\}$, and put $\delta=|S-k|$. Then

$$
\boxed{
\Phi(r)\ge b_{n-1}(k/n)-\delta.
}
\tag{4}
$$

In particular,

$$
\boxed{
\Phi(r)\ge
b_{n-1}(\bar r)
-\left(2-\frac1n\right)\delta.
}
\tag{5}
$$

### Proof

Choose $r'\in[0,1]^n$ with $\sum r_i'=k$ and

$$
\sum_i|r_i-r_i'|=\delta.
$$

This can be achieved by only decreasing coordinates if $S>k$, or only increasing them if $S<k$.

By the integer-mean theorem, there is a randomized threshold $f$ such that

$$
I_i^{r'}(f)\ge b_{n-1}(k/n)
$$

for every $i$.

Couple the product Bernoulli distributions with parameters $r_{-i}$ and $r'_{-i}$. Their total variation distance is at most

$$
\sum_{j\ne i}|r_j-r_j'|\le\delta.
$$

Since the pivotal increment of a monotone function takes values in $[0,1]$,

$$
I_i^r(f)\ge I_i^{r'}(f)-\delta.
$$

This establishes (4). The binomial modal-mass function is $(n-1)$\-Lipschitz, so

$$
\left|b_{n-1}(\bar r)-b_{n-1}(k/n)\right|
\le\frac{n-1}{n}\delta,
$$

which gives (5). $\square$
