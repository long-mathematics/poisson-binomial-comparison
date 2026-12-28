# A Bernoulli projection bound for Poisson homogenization

[Research note](poisson-bernoulli-projection.pdf) · [LaTeX](poisson-bernoulli-projection.tex)

Record one yes/no outcome per observation and apply the [sharp Bernoulli theorem](../../bernoulli/bernoulli-homogenization.pdf). For arbitrary laws and every $n$ this bounds $D$ below by $8/9$ of the matching binomial distance, or by the exact constant $\rho_n$ at the first and last count thresholds.

For Poisson lists, if the event that all counts are zero is an optimal test for $H$, then $D\ge\rho_nH$. For $n\ge3$ the constant is at least $\rho_3=0.92495\ldots$, above $c_2=0.907678\ldots$. The proof is analytic and uses no certificate.

**Scope.** This covers some lists with low rates, and those lists are far from extremal. The bound does not reach the near-extremal triples, where one event per observation gives only about $0.843$. The all-length conjecture remains open.

`python3 check.py` reproduces the numerical illustrations in about three minutes with NumPy and SciPy. They are not part of the proof.
