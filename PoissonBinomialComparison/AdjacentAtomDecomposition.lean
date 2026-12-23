import PoissonBinomialComparison.FixedMeanAdjacentAtoms
import PoissonBinomialComparison.Deterministic

/-!
# Shifted-binomial reduction for a weighted adjacent-atom objective

At a fixed feasible mean, the objective has a minimizing Poisson-binomial
law consisting of deterministic successes plus a homogeneous binomial block.
The paper's further comparison of the finitely many blocks is not proved here.
-/

namespace PoissonBinomialComparison

open scoped BigOperators
open Finset

noncomputable section

/-- A weighted adjacent-atom minimizer has a shifted-binomial count law. -/
theorem exists_weightedAdjacentAtom_minimizer_shifted_binomial {n : ℕ}
    (μ w : ℝ) (hμ0 : 0 ≤ μ) (hμn : μ ≤ n) (k : ℕ) :
    ∃ p ∈ parameterSlice n μ,
      (∀ q ∈ parameterSlice n μ,
        weightedAdjacentAtomObjective w k p ≤ weightedAdjacentAtomObjective w k q) ∧
      ∃ (t : ℝ) (J M : ℕ), 0 ≤ t ∧ t ≤ 1 ∧ J + M ≤ n ∧
        μ = (J : ℝ) + M * t ∧
        ∀ z : ℤ, pbMassIntOn p univ z =
          pbMassIntOn (fun _ : Fin M ↦ t) univ (z - J) := by
  obtain ⟨p, hp, hmin, heq⟩ :=
    exists_weightedAdjacentAtom_minimizer_equal_interior μ w hμ0 hμn k
  obtain ⟨t, J, M, ht0, ht1, hcard, hsum, hmass⟩ :=
    equal_interior_binomial_decomposition hp.1 heq
  refine ⟨p, hp, hmin, t, J, M, ht0, ht1, hcard, ?_, hmass⟩
  exact hp.2.symm.trans hsum

end

end PoissonBinomialComparison
