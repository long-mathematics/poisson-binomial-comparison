# Optional Hoeffding tail replay

This small package independently checks one tail comparison used by the
Bernoulli homogenization development. It does not prove the paper's full
8/9 total-variation bound.

## Replay

The package is intended to live at
`research/homogenization/bernoulli/hoeffding-replay/` in the project. From
there, it finds the project root four directories above. Pass a different
checkout path as the first argument if needed:

```bash
./scripts/setup.sh
# or
./scripts/setup.sh /absolute/path/to/poisson-binomial-comparison
```

The script checks that the project checkout is clean, including this package, and
descends from revision `be545d8676b57aab25d2681f2116756c03e584d2`, then
verifies its Lean pin and Mathlib revision. It fetches sparse source trees at
exact commits under `.deps/`, links the project and upstream `PaperLib` source
into this package, runs `lake update`, and builds `Check`. Generated files,
links, checkouts, and the Lake manifest are ignored here.

The checked consequence is `pbTail_le_constMean_of_mean_le_threshold` in
`Bridge/PoissonBinomialTail.lean`. For valid `p : Fin n → ℝ`, `0 < n`,
`k < n`, and `∑ i, p i ≤ k`, it proves

```lean
pbTail p (k + 1) ≤ pbTail (fun _ : Fin n ↦ parameterMean p) (k + 1)
```

The proof converts the project subset weights to TauCeti's `unitInterval`
representation, identifies the upper tail with the complement of the lower
CDF, and applies Hoeffding's homogeneous lower-tail extremal theorem.
Reflection also proves the opposite comparison when the mean is above the
threshold. If a maximizing homogeneous threshold separates the two means,
`homogenizedProductTV_le_of_straddling_threshold` proves the stronger `H ≤ V`;
`eightNinths_lt_productTV_of_straddling_threshold` proves the paper's strict
`8/9` bound in that case whenever `H > 0`.

`Check.lean` runs `#print axioms` on the external theorem and the derived
project theorems. The expected output is only Lean's standard axioms:
`propext`, `Classical.choice`, and `Quot.sound`.

## Pinned sources and attribution

- Minimum project checkout: `be545d8676b57aab25d2681f2116756c03e584d2`
- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Google DeepMind Formal Papers: `73c76b4ba5589d4214cc55baeacc7d3984d29c86`
- TauCeti: `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`

The imported PaperLib theorem source is under the upstream Formal Papers
Apache-2.0 license. It is used from a sparse checkout and is not copied into
this package. The underlying extremal result is Hoeffding's 1956 theorem on
the distribution of successes in independent trials.
