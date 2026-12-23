import PoissonBinomialComparison.Homogenization
import PoissonBinomialComparison.TwoDimensionalEquality
import PoissonBinomialComparison.HomogenizationReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting identities for the ordered two-coordinate bound

This file proves that pooled mean parameters remain valid and derives a
closed formula for the homogenized total variation in dimension two. The
ordered `8/9` lower bound is not yet proved here.
-/

namespace PoissonBinomialComparison

open scoped BigOperators

noncomputable section

private theorem parameterMean_mem_unit {p : Fin 2 → ℝ}
    (hp : ValidParameters p) : 0 ≤ parameterMean p ∧ parameterMean p ≤ 1 := by
  simp only [parameterMean, Fin.sum_univ_two]
  constructor <;> linarith [hp 0, hp 1]

private theorem mean_pair_admissible {p q : Fin 2 → ℝ}
    (h : AdmissiblePair p q) :
    AdmissiblePair (fun _ : Fin 2 ↦ parameterMean p)
      (fun _ ↦ parameterMean q) := by
  have hp := parameterMean_mem_unit h.1
  have hq := parameterMean_mem_unit h.2.1
  have hmean : parameterMean q ≤ parameterMean p := by
    simp only [parameterMean, Fin.sum_univ_two]
    nlinarith [h.2.2 0, h.2.2 1]
  rw [admissiblePair_iff]
  intro i
  exact ⟨hq.1, hmean, hp.2⟩

/-- The pooled TV in dimension two depends only on the gap and the sum of
coordinate midpoints. -/
theorem homogenizedProductTV_two_formula {p q : Fin 2 → ℝ}
    (h : AdmissiblePair p q) :
    homogenizedProductTV p q =
      meanGap p q / 2 +
        |meanGap p q / 2 -
          meanGap p q * (((p 0 + q 0) / 2) + ((p 1 + q 1) / 2)) / 2| := by
  let a : ℝ := parameterMean p
  let b : ℝ := parameterMean q
  have hmeanGap : meanGap (fun _ : Fin 2 ↦ a) (fun _ ↦ b) = meanGap p q := by
    simp [meanGap, Fin.sum_univ_two, a, b, parameterMean]
    ring
  have hmeanDiff : a - b = meanGap p q / 2 := by
    simp [meanGap, Fin.sum_univ_two, a, b, parameterMean]
    ring
  have hmeanSum : a + b = ((p 0 + q 0) / 2) + ((p 1 + q 1) / 2) := by
    simp [a, b, parameterMean, Fin.sum_univ_two]
    ring
  have hprod : a * a - b * b =
      meanGap p q * (((p 0 + q 0) / 2) + ((p 1 + q 1) / 2)) / 2 := by
    calc
      a * a - b * b = (a - b) * (a + b) := by ring
      _ = meanGap p q * (((p 0 + q 0) / 2) + ((p 1 + q 1) / 2)) / 2 := by
        rw [hmeanDiff, hmeanSum]
        ring
  unfold homogenizedProductTV
  rw [productTV_two_eq_abs (mean_pair_admissible h), hmeanGap, hmeanDiff, hprod]
  ring

/-- The difference between the heterogeneous and pooled product increments is
controlled by midpoint imbalance. -/
theorem midpoint_product_deviation_bound {d0 d1 c0 c1 : ℝ}
    (hc00 : 0 ≤ c0) (hc01 : c0 ≤ 1)
    (hc10 : 0 ≤ c1) (hc11 : c1 ≤ 1) :
    |d0 * c1 + d1 * c0 - (d0 + d1) * (c0 + c1) / 2| ≤
      |d0 - d1| / 2 * (1 - |1 - (c0 + c1)|) := by
  let a : ℝ := |1 - (c0 + c1)| / 2
  have hv0 : 0 ≤ c0 + c1 := by linarith
  have hv2 : c0 + c1 ≤ 2 := by linarith
  have hcdiff : |c0 - c1| ≤ 1 - 2 * a := by
    by_cases hv : c0 + c1 ≤ 1
    · have hleft : |c0 - c1| ≤ c0 + c1 :=
        abs_le.mpr ⟨by linarith [hc00, hc10], by linarith [hc00, hc10]⟩
      have ha : 1 - 2 * a = c0 + c1 := by
        dsimp [a]
        rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (c0 + c1))]
        ring
      linarith
    · have hright : |c0 - c1| ≤ 2 - (c0 + c1) :=
        abs_le.mpr ⟨by linarith [hc01, hc11], by linarith [hc01, hc11]⟩
      have ha : 1 - 2 * a = 2 - (c0 + c1) := by
        dsimp [a]
        rw [abs_of_nonpos (by linarith : 1 - (c0 + c1) ≤ 0)]
        ring
      linarith
  have hdev : d0 * c1 + d1 * c0 - (d0 + d1) * (c0 + c1) / 2 =
      (d0 - d1) * (c1 - c0) / 2 := by ring
  rw [hdev, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp [a] at hcdiff ⊢
  have hmul := mul_le_mul_of_nonneg_left hcdiff (abs_nonneg (d0 - d1))
  have hscale : |d0 - d1| * (1 - 2 * (|1 - (c0 + c1)| / 2)) =
      |d0 - d1| * (1 - |1 - (c0 + c1)|) := by ring
  rw [hscale] at hmul
  have hsym : |c1 - c0| = |c0 - c1| := by
    rw [show c1 - c0 = -(c0 - c1) by ring, abs_neg]
  rw [hsym]
  nlinarith

end

end PoissonBinomialComparison
