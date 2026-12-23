# An independent two-coordinate check

This checks the non-strict `8/9` comparison in dimension two. It is a
paper-and-pencil argument; a separate Lean module proves the same non-strict
case. Neither verifies the all-dimensional result.

By the mean-preserving resampling reduction, it suffices to consider
`0 ≤ qᵢ ≤ pᵢ ≤ 1`. Put `dᵢ = pᵢ − qᵢ`, `Δ = d₀+d₁` and
`cᵢ = (pᵢ+qᵢ)/2`. If `Δ=0`, the averaged laws coincide. Otherwise define

```
a = |1 − c₀ − c₁|/2,   x = |d₀ − d₁|/(2Δ),
g = p₀p₁ − q₀q₁,       gH = Δ(c₀+c₁)/2.
```

Here `0 ≤ a ≤ 1/2`. Direct expansion gives
`g−gH = (d₀−d₁)(c₁−c₀)/2`. Because `c₀,c₁ ∈ [0,1]`,
`|c₀−c₁| ≤ min(c₀+c₁, 2−c₀−c₁) = 1−2a`; hence
`|g−gH|/Δ ≤ x(1−2a)`.

The exact two-coordinate product-TV formula and the triangle inequality give

```
V/Δ ≥ 1/2 + max(|1/2 − g/Δ|, x)
    ≥ 1/2 + max(a − x(1−2a), x).
```

The two affine functions inside the maximum meet at
`x* = a/[2(1−a)]`. For `x ≤ x*` the first is at least `x*`; for
`x ≥ x*` the second is at least `x*`. Thus `V/Δ ≥ 1/[2(1−a)]`.
The homogeneous product formula gives `H/Δ = 1/2+a`, and

```
1/[2(1−a)] − (8/9)(1/2+a) = (4a−1)²/[18(1−a)] ≥ 0.
```

All denominators are positive because `Δ>0` and `a≤1/2`. This proves the
non-strict inequality in dimension two, including boundary parameters. The
separate Lean sharpness construction verifies that no larger uniform
coefficient works. The argument above does not by itself establish the
strictness statement or any higher-dimensional case.
