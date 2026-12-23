import PoissonBinomialComparison.FixedMean

/-!
# Fixed-mean adjacent-atom minimizers

For every feasible mean, a weighted sum of two adjacent Poisson-binomial
masses has a minimizer whose strictly interior coordinates are equal. This
formalizes the fixed-mean reduction only; it does not establish an endpoint
reduction or the homogenization bound.
-/

namespace PoissonBinomialComparison

open scoped BigOperators
open Finset

noncomputable section

variable {n : ℕ}

/-- The weighted adjacent-atom objective, with weight on the lower atom. -/
def weightedAdjacentAtomObjective (w : ℝ) (k : ℕ) (p : Fin n → ℝ) : ℝ :=
  w * pbMass p k + (1 - w) * pbMass p (k + 1)

theorem weightedAdjacentAtomObjective_eq_randomizedSlopeOn
    (p : Fin n → ℝ) (w : ℝ) (k : ℕ) :
    weightedAdjacentAtomObjective w k p = randomizedSlopeOn p univ w (k + 1) := by
  simp [weightedAdjacentAtomObjective, randomizedSlopeOn, pbMass]
  ring

@[fun_prop] theorem continuous_weightedAdjacentAtomObjective (w : ℝ) (k : ℕ) :
    Continuous (weightedAdjacentAtomObjective (n := n) w k) := by
  unfold weightedAdjacentAtomObjective
  fun_prop

/-- A weighted adjacent mass retains the symmetric quadratic pair update
property because it is a linear combination of two count masses. -/
theorem weightedAdjacentAtom_symmetricQuadraticUpdates (w : ℝ) (k : ℕ) :
    SymmetricQuadraticUpdates (weightedAdjacentAtomObjective (n := n) w k) := by
  intro p i j hij
  obtain ⟨A₀, B₀, C₀, h₀⟩ := pbMass_symmetricQuadraticUpdates (n := n) k p i j hij
  obtain ⟨A₁, B₁, C₁, h₁⟩ := pbMass_symmetricQuadraticUpdates (n := n) (k + 1) p i j hij
  refine ⟨w * A₀ + (1 - w) * A₁,
    w * B₀ + (1 - w) * B₁,
    w * C₀ + (1 - w) * C₁, ?_⟩
  intro u v
  simp only [weightedAdjacentAtomObjective, h₀ u v, h₁ u v]
  ring

/-- At any feasible fixed mean, the weighted adjacent-atom objective has a
minimizer with all strictly interior coordinates equal. The weight need not be
restricted to `[0,1]` for this compactness and quadratic-update conclusion. -/
theorem exists_weightedAdjacentAtom_minimizer_equal_interior
    (μ w : ℝ) (hμ0 : 0 ≤ μ) (hμn : μ ≤ n) (k : ℕ) :
    ∃ p ∈ parameterSlice n μ,
      (∀ q ∈ parameterSlice n μ,
        weightedAdjacentAtomObjective w k p ≤ weightedAdjacentAtomObjective w k q) ∧
      ∀ i j, (0 < p i ∧ p i < 1) → (0 < p j ∧ p j < 1) → p i = p j := by
  obtain ⟨p, hp, hmin, hsec⟩ :=
    exists_lexicographic_minimizer (isCompact_parameterSlice (n := n) μ)
      (parameterSlice_nonempty (n := n) μ hμ0 hμn)
      (weightedAdjacentAtomObjective w k) squareSum
      (continuous_weightedAdjacentAtomObjective w k) continuous_squareSum
  exact ⟨p, hp, hmin,
    interior_coordinates_eq_of_minimal_squareSum
      (weightedAdjacentAtom_symmetricQuadraticUpdates w k) hp hmin hsec⟩

end

end PoissonBinomialComparison
