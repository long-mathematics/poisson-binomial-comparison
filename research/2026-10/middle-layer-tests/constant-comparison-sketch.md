## Strict monotonicity of the sharp sparse constants

We can also establish rigorously that

$$
\boxed{
\frac89=C_2<C_3<C_4<\cdots<1,
\qquad C_n\longrightarrow1.
}
$$

This is not merely a numerical observation.

Set $k=n-1$ and $u=kt$. Then

$$
C_{k+1}=\min_{0<u<1}F_k(u),
$$

where

$$
F_k(u)=
\frac{(1-u/k)^k}
{(1-u^2/k)(1-u/(k+1))^k}.
$$

Differentiation shows that its minimizer is unique. It lies at $u_1=1/2$ for $k=1$, and in $0<u_k<1/2$ for every $k\ge2$.

The key comparison is

$$
\boxed{
F_{k+1}(u)>F_k(u)
\qquad(0<u\le1/2).
}
$$

Here is an analytic verification. For real $x\ge2$, logarithmic differentiation gives

$$
\begin{aligned}
\frac{\partial}{\partial x}\log F_x(u)
={}&u\int_0^1
\frac{x^2-v^2+uv}
{(x+v)^2(x+v-u)^2}\,dv\\
&-\frac{u^2}{x(x-u^2)}.
\end{aligned}
$$

The integral is bounded below by

$$
\frac1{(x+1)^2}
+\frac{u(4x^2+3x+1)}{2x^2(x+1)^3}.
$$

For $0<u\le1/2$, this exceeds $u/[x(x-u^2)]$. The last comparison reduces to positivity of

$$
8x^4+4x^3-20x^2-7x-1,
$$

which holds for $x\ge2$. The remaining comparison $F_2(u)>F_1(u)$ follows directly from positivity of

$$
12-26u+21u^2-5u^3
$$

on $0<u\le1/2$.

Thus

$$
C_{n+1}=F_n(u_n)>F_{n-1}(u_n)\ge C_n.
$$

Finally, expanding the unique minimizing root gives

$$
t_n=\frac1{2n}+\frac3{8n^2}+O(n^{-3}),
$$

and hence

$$
\boxed{
C_n=1-\frac1{4n}+\frac1{16n^2}+O(n^{-3}).
}
$$

This proves both strict monotonicity and convergence to one for the sharp sparse-regime constants.
