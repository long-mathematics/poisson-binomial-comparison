# Complementary OR and AND merges in product Bernoulli comparisons

The finite example rules out the asserted pairwise spread condition. The global padding and dichotomy statements retain the status assigned in the draft. Recovered from the October discussion “Dichotomy Lemma Proof Strategy”.

Run `python check_merges.py` for the independent rational-arithmetic replay of all 12 merges in the example.

Let
$$
d_i=p_i-q_i,\qquad \Delta=\sum_i d_i,\qquad
A=\sum_i p_i,\quad B=\sum_iq_i,
$$
and write
$$
\delta_n(A,B)
=
d_{\rm TV}\!\left(\operatorname{Bin}\!\left(n,\frac An\right),
\operatorname{Bin}\!\left(n,\frac Bn\right)\right).
$$

### 1. The merge induction itself is correct

For an OR merge of $i,j$,
$$
p'_{ij}=p_i+p_j-p_ip_j,\qquad
q'_{ij}=q_i+q_j-q_iq_j,
$$
and for an AND merge,
$$
p'_{ij}=p_ip_j,\qquad q'_{ij}=q_iq_j.
$$
In either case this is a deterministic function of the original product sample, the remaining coordinates stay independent, and therefore
$$
T_n(p,q)\ge T_{n-1}(p',q').
$$

So if the new binomial benchmark is at least the old one, induction closes exactly as Claude says.

### 2. There is a very useful OR/AND complementarity identity

Define the loss in total mean gap under the two possible merges:
$$
g^\vee_{ij}=p_ip_j-q_iq_j,
$$
and
$$
g^\wedge_{ij}
=(1-q_i)(1-q_j)-(1-p_i)(1-p_j).
$$
Then
$$
\boxed{g^\vee_{ij}+g^\wedge_{ij}=d_i+d_j.}
$$

Indeed,
$$
g^\vee_{ij}
=q_i d_j+q_jd_i+d_id_j,
$$
while
$$
g^\wedge_{ij}
=(1-q_i)d_j+(1-q_j)d_i-d_id_j.
$$

Thus for every pair $i,j$, one of OR or AND loses at most
$$
\frac{d_i+d_j}{2}.
$$
Taking the two smallest $d_i$'s gives
$$
\boxed{\min(g^\vee_{ij},g^\wedge_{ij})\le \frac{\Delta}{n}}
$$
for some pair.

That is a genuine global structural fact and seems more useful than trying initially to show $q_iq_j$ is bounded below.

### 3. In fact, the proposed $q_iq_j$-spread statement is false

There are configurations with a coordinate exactly at $q_i=0$ for which **every OR and every AND merge fails**.

A simple rational example in dimension $4$ is
$$
q=\left(0,\frac14,\frac14,\frac14\right),
\qquad
p=\left(\frac12,\frac23,\frac35,\frac35\right).
$$

Here
$$
\delta_4(A,B)
=\frac{239304917}{368640000}
\approx0.64915613.
$$

I checked all $12$ merges: six OR and six AND. The largest benchmark-retention ratio is only
$$
\max_{\text{all merges}}
\frac{\delta_3(A',B')}{\delta_4(A,B)}
\approx 0.945234<1.
$$

Yet $q_1q_j=0$ for every $j$, so no conclusion of the form
$$
q_iq_j\ge\eta>0\qquad\forall i\ne j
$$
can follow from merge failure.

And, importantly, the dichotomy itself is working beautifully here: the count certificate gives
$$
D_2=\frac{1577}{2400}\approx0.6570833,
$$
hence
$$
\frac{D_2}{\delta_4(A,B)}
\approx1.01221,
$$
or
$$
\frac{D_2}{(8/9)\delta_4(A,B)}
\approx1.138.
$$

So this is not a counterexample to Claude’s plan. It tells us what “spread” really means: it has to involve the **moving masses $d_i$** and merge losses, not merely the locations $q_i$.

### 4. Generalized padding becomes especially important

The conjectural padding statement is
$$
\boxed{
\delta_n(A+x,B+x)\le\delta_{n-1}(A,B),
\qquad 0\le x\le1.
}
\tag{P}
$$

I independently optimized this numerically for $2\le n\le15$; I found no violation, with minima differing from equality only at numerical roundoff.

More importantly, if (P) is proved, every merge acquires a very clean interpretation.

Any OR or AND merge can be written
$$
A'=A-v-g,\qquad B'=B-v,
$$
where $v\in[0,1]$ is the amount removed from the $q$-mean and $g$ is the gap lost.

For OR,
$$
v^\vee=q_iq_j,\qquad g^\vee=p_ip_j-q_iq_j.
$$

For AND,
$$
v^\wedge=q_i+q_j-q_iq_j,
$$
$$
g^\wedge=(1-q_i)(1-q_j)-(1-p_i)(1-p_j).
$$

Padding then gives immediately
$$
\boxed{
\delta_{n-1}(A-v-g,B-v)
\ge \delta_n(A-g,B).
}
\tag{1}
$$
Using padding with $x=v+g$ instead gives
$$
\boxed{
\delta_{n-1}(A-v-g,B-v)
\ge \delta_n(A,B+g).
}
\tag{2}
$$

So
$$
\delta_{\rm merge}
\ge
\max\{\delta_n(A-g,B),\,\delta_n(A,B+g)\}.
$$

Even better, define the **padding gain**
$$
\Pi_n(C,D;x)
=
\delta_{n-1}(C,D)-\delta_n(C+x,D+x).
$$
Then a merge satisfies the exact decomposition
$$
\boxed{
\delta_{\rm merge}-\delta_n(A,B)
=
\Pi_n(A-v-g,B-v;v)
-
\bigl[\delta_n(A,B)-\delta_n(A-g,B)\bigr].
}
\tag{3}
$$

Thus merge success is literally:

> dimension/padding gain $\ge$ penalty from losing gap $g$.

That seems to be the right analytic language for the dichotomy.

### 5. This suggests a better “spread lemma”

Assuming padding, define the critical loss
$$
\gamma_n(A,B;v)
=
\sup\Bigl\{
g\ge0:
\delta_{n-1}(A-v-g,B-v)\ge\delta_n(A,B)
\Bigr\}.
$$

Then a merge with parameters $(v,g)$ succeeds exactly when
$$
g\le\gamma_n(A,B;v).
$$

Consequently, if **both** merges of a pair $i,j$ fail,
$$
g^\vee_{ij}>
\gamma_n(A,B;q_iq_j),
$$
and
$$
g^\wedge_{ij}>
\gamma_n(A,B;q_i+q_j-q_iq_j).
$$
Adding and using $g^\vee+g^\wedge=d_i+d_j$,
$$
\boxed{
d_i+d_j>
\gamma_n(A,B;q_iq_j)
+
\gamma_n(A,B;q_i+q_j-q_iq_j).
}
\tag{4}
$$

This is, I think, the correct replacement for Claude’s proposed
$q_iq_j\ge\eta$.

It is a **pairwise lower bound on moving mass**, with the threshold determined purely by binomial quantities.

### 6. It interfaces exactly with the count certificate

Along
$$
r_i(t)=q_i+t d_i,
$$
the count-tail difference has the pivotal representation
$$
D_k
=
\int_0^1
\sum_i d_i\,
\Pr_{r(t)_{-i}}
(S_{-i}=k-1)\,dt.
\tag{5}
$$

Meanwhile
$$
\delta_n(A,B)
=
\max_k
\int_0^1
\Delta\,
\binom{n-1}{k-1}
\left(\frac{B+t\Delta}{n}\right)^{k-1}
\left(1-\frac{B+t\Delta}{n}\right)^{n-k}
dt.
\tag{6}
$$

So after normalizing
$$
w_i=\frac{d_i}{\Delta},
$$
the residual “every merge fails” regime gives pairwise restrictions on precisely the same weights $w_i$ occurring in the pivotal mixture (5). That is much closer to the pivotal-smoothing machinery we have already been developing than a condition on the $q_i$'s alone.
