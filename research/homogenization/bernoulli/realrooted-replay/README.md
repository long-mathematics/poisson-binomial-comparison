# Single factor deletion mixture replay

This scratch module proves that, for `p i ∈ [0,1]`, nonnegative weights with
at least one positive entry give a weighted mixture of one-factor deletion
products strictly interlaced by the full Bernoulli product. The theorem is
`DeletionMixtureAudit.bernoulliDeletionMixture_strictInterl`. It covers repeated
linear factors and the boundary case `p i = 0`. The result concerns this
single-factor mixture; it does not prove a general deletion interlacing result
for arbitrary real-rooted polynomials. With normalized weights, the module also
proves `bernoulliDeletionMixture_normalized` and assembles the exact three
conditions `P.Splits`, `HasNonnegCoeffs P`, and `P.eval 1 = 1` in
`bernoulliDeletionMixture_harperInputs`. It does not invoke or prove Harper's
factorization theorem.

## Reproduction

Use Lean 4.36.0 and the public RealRooted source at commit
`a145860f9961af13764d8e9d4ecf38aa23d39c3a`:

```sh
git clone https://github.com/PerAlexandersson/RealRooted.git
cd RealRooted
git checkout a145860f9961af13764d8e9d4ecf38aa23d39c3a
lake exe cache get
lake build RealRooted.WeightedSum RealRooted.GarloffWagner.KreinExpansion
lake env lean -o .lake/build/lib/lean/DeletionMixture.olean /absolute/path/to/DeletionMixture.lean
lake env lean /absolute/path/to/AxiomCheck.lean
```

The pinned checkout declares `leanprover/lean4:v4.36.0` and pins Mathlib to
`v4.36.0`. The checked run built the two external modules successfully and
compiled `DeletionMixture.lean` with no warnings. The axiom check reports only
Lean's standard `[propext, Classical.choice, Quot.sound]` for the external
interlacing and weighted-sum declarations and for the three assembled
deletion-mixture theorems.
