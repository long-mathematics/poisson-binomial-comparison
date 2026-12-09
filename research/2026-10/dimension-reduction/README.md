# An obstruction to reducing a Bernoulli comparison by replacing two coordinates

The October file library preserved the [exact verifier](dimension_reduction_audit.py) and its [rational subdivision certificates](dimension_reduction_certificates.json). This proof guide was reconstructed from those files.

For parameter vectors $p,q$, let $V$ be the total variation distance between their product laws on bit vectors. Let $H$ be the total variation distance between binomial laws of the same dimension with success probabilities equal to the respective coordinate means. Write $R=V/H$ when $H>0$. For

$$
p=(3/5,3/5,3/5,91/120),\qquad q=(1/2,1/2,1/2,364/625),
$$

direct enumeration gives $R=8736000000000000/8749255744393109<999/1000$. Keep any two coordinates, and replace the two others by a single coordinate with arbitrary success probabilities $u,v$ in the two laws. Every resulting three-coordinate comparison satisfies $V\ge(999/1000)H$.

## Proof by rational subdivision

There are two retained pairs up to permutation. Write $a_i,b_i$ for their four product-atom probabilities. After adjoining $(u,v)$ the product distance is

$$
V(u,v)=\tfrac12\sum_i\bigl(|a_i u-b_i v|+|a_i(1-u)-b_i(1-v)|\bigr).
$$

The zero lines of the affine expressions inside the absolute values cut the unit square into polygons. On each polygon $V$ is affine. For binomial laws the likelihood ratio is monotone in the count, so $H$ equals the largest absolute tail difference. At dimension three the three nonconstant tails are $3z-3z^2+z^3$, $3z^2-2z^3$ and $z^3$, evaluated at the two new means. The endpoint cases follow by continuity.

On a triangle contained in a sign polygon, each inequality $V\ge cH$ reduces to six cubic polynomial inequalities, one for each tail and each sign. The verifier computes each polynomial's Bernstein coefficients on the triangle by polarization. Since the Bernstein basis is nonnegative, nonnegative coefficients imply the inequality throughout the triangle, including its edges. The program also checks that the rational triangles lie in the unit square, have disjoint interiors, cover its area and cross no sign line.

For two ordinary retained coordinates the 64 terminal triangles certify $c=999/1000$. For one ordinary and one exceptional coordinate the 26 terminal triangles certify $c=1$. These two cases prove the assertion over the entire square.

The restriction on retaining coordinates matters. The separate global replacement $p'=(1,3/4,3/4)$ and $q'=(124/125,747/1000,747/1000)$ has ratio $30364632/32629093$, below the source ratio. The code also constructs a positive-gap replacement from a strictly better tangent ratio in its endpoint family. Unrestricted dimension monotonicity remains open in this calculation.

## Reproduce the certificates

Run these commands in this directory. The check regenerates the two subdivisions and compares all 1,330 lines, including the example ratios and the explicit endpoint perturbation.

```sh
python3 dimension_reduction_audit.py --write-certificate /tmp/bernoulli-dimension-replay.json
cmp dimension_reduction_certificates.json /tmp/bernoulli-dimension-replay.json
```
