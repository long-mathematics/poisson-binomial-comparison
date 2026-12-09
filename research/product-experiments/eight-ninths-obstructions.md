# Two obstructions to strengthening the Bernoulli 8/9 conjecture

Examples from August and September, recovered and checked again in November 2026. The fixed-gap theorem in the companion note uses a different benchmark.

## Three possible outcomes

The August record contains the following family on $\{0,1,2\}$:
$$
\begin{aligned}
P_1&=(\varepsilon,1-\varepsilon,0),
& P_2&=(1,0,0),\\
Q_1&=(0,1,0),
& Q_2&=(1-\varepsilon,0,\varepsilon).
\end{aligned}
$$

I have rechecked its arithmetic independently. It gives
$$
D=\operatorname{TV}(P_1\otimes P_2,Q_1\otimes Q_2)
=\varepsilon,
$$
but
$$
H=\operatorname{TV}(\bar P^{\otimes2},\bar Q^{\otimes2})
=\frac{\varepsilon(3-\varepsilon)}2.
$$
Consequently,
$$
\frac DH=\frac2{3-\varepsilon}\longrightarrow\frac23.
$$

For the concrete choice $\varepsilon=\frac12$,
$$
D=\frac12,\qquad H=\frac58,
$$
whereas the proposed general $8/9$ inequality would require
$$
\frac12\ge\frac89\cdot\frac58=\frac59,
$$
which is false.

## Count tails in place of product distance

The September correction used
$$
p=\left(\frac14,\frac12\right),
\qquad
q=\left(0,\frac12\right).
$$
For this pair,
$$
T(p,q)=\frac18,
$$
while
$$
H(p,q)=
\operatorname{TV}\!\left(
\operatorname{Bin}\left(2,\frac38\right),
\operatorname{Bin}\left(2,\frac14\right)
\right)
=\frac{11}{64}.
$$
Thus
$$
\frac{T}{H}=\frac8{11}<\frac89.
$$

But the **product** distance is
$$
V(p,q)=\frac14,
$$
because the second coordinate is identical under both hypotheses. The actual Bernoulli conjecture is perfectly consistent with this example.
