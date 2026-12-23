import PoissonBinomialComparison.TwoDimensional

/-!
# Scaling positive coordinate gaps

For two vectors with a positive total gap, one can reduce the positive
coordinate gaps by a common factor and set nonpositive gaps to zero. The new
upper vector stays above the lower vector, remains in `[0, 1]`, and has the
same total sum as the original upper vector.
-/

namespace PoissonBinomialComparison

open scoped BigOperators

noncomputable section

/-- Scale the positive coordinate gaps of `p` above `q` so the resulting
vector is coordinatewise above `q`, stays in `[0, 1]`, and has the same sum
as `p`. This is the algebraic mean-preserving part of the order reduction. -/
theorem exists_mean_preserving_scaled_positive_gaps
    {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hgap : 0 < ∑ i, (p i - q i)) :
    ∃ t : ℝ, ∃ p' : Fin n → ℝ,
      0 < t ∧ t ≤ 1 ∧
      (∀ i, p' i = q i + t * max (p i - q i) 0) ∧
      (∀ i, q i ≤ p' i ∧ p' i ≤ 1) ∧
      ∑ i, p' i = ∑ i, p i := by
  let d : Fin n → ℝ := fun i ↦ p i - q i
  let A : ℝ := ∑ i, max (d i) 0
  have hgap' : 0 < ∑ i, d i := by
    simpa [d] using hgap
  have hgap_le : ∑ i, d i ≤ A := by
    dsimp [A]
    exact Finset.sum_le_sum fun i _ ↦ le_max_left (d i) 0
  have hA_pos : 0 < A := lt_of_lt_of_le hgap' hgap_le
  let t : ℝ := (∑ i, d i) / A
  have ht_pos : 0 < t := div_pos hgap' hA_pos
  have ht_le : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ hA_pos]
    simpa using hgap_le
  let p' : Fin n → ℝ := fun i ↦ q i + t * max (d i) 0
  have htA : t * A = ∑ i, d i := by
    dsimp [t]
    exact div_mul_cancel₀ _ (ne_of_gt hA_pos)
  refine ⟨t, p', ht_pos, ht_le, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    constructor
    · dsimp [p']
      have hpos : 0 ≤ max (d i) 0 := le_max_right _ _
      nlinarith [mul_nonneg (le_of_lt ht_pos) hpos]
    · dsimp [p']
      have hpos : 0 ≤ max (d i) 0 := le_max_right _ _
      have hscaled : t * max (d i) 0 ≤ max (d i) 0 := by
        calc
          t * max (d i) 0 ≤ 1 * max (d i) 0 :=
            mul_le_mul_of_nonneg_right ht_le hpos
          _ = max (d i) 0 := by ring
      have hbase : q i + max (d i) 0 ≤ 1 := by
        by_cases hqi : q i ≤ p i
        · rw [max_eq_left (sub_nonneg.mpr hqi)]
          linarith [(hp i).2]
        · have hpq : p i ≤ q i := le_of_lt (lt_of_not_ge hqi)
          rw [max_eq_right (sub_nonpos.mpr hpq)]
          simpa using (hq i).2
      linarith
  · calc
      ∑ i, p' i = ∑ i, (q i + t * max (d i) 0) := by rfl
      _ = (∑ i, q i) + t * A := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i, q i) + ∑ i, d i := by rw [htA]
      _ = ∑ i, (q i + d i) := by rw [Finset.sum_add_distrib]
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring

end

end PoissonBinomialComparison
