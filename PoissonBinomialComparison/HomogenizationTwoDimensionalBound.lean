import PoissonBinomialComparison.HomogenizationTwoDimensional
import PoissonBinomialComparison.HomogenizationScalarComparison
import PoissonBinomialComparison.HomogenizationReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-coordinate Bernoulli homogenization comparison

This module assembles the exact two-coordinate identities and the scalar
comparison into the ordered dimension-two `8/9` bound, then applies the
mean-preserving ordering reduction for the unrestricted dimension-two result.
-/

namespace PoissonBinomialComparison

noncomputable section

theorem homogenization_bound_two_ordered {p q : Fin 2 → ℝ}
    (h : AdmissiblePair p q) :
    (8 / 9 : ℝ) * homogenizedProductTV p q ≤ productTV p q := by
  have hgap_nonneg : 0 ≤ meanGap p q := by
    simp only [meanGap, Fin.sum_univ_two]
    nlinarith [h.2.2 0, h.2.2 1]
  by_cases hgap_zero : meanGap p q = 0
  · rw [homogenizedProductTV_eq_zero_of_meanGap_eq_zero p q hgap_zero]
    simpa using productTV_nonneg p q
  · have hgap_pos : 0 < meanGap p q :=
      lt_of_le_of_ne hgap_nonneg (Ne.symm hgap_zero)
    let d0 : ℝ := p 0 - q 0
    let d1 : ℝ := p 1 - q 1
    let c0 : ℝ := (p 0 + q 0) / 2
    let c1 : ℝ := (p 1 + q 1) / 2
    let Δ : ℝ := meanGap p q
    let g : ℝ := p 0 * p 1 - q 0 * q 1
    let a : ℝ := |1 - (c0 + c1)| / 2
    let x : ℝ := |d0 - d1| / (2 * Δ)
    have hd0 : 0 ≤ d0 := by dsimp [d0]; exact sub_nonneg.mpr (h.2.2 0)
    have hd1 : 0 ≤ d1 := by dsimp [d1]; exact sub_nonneg.mpr (h.2.2 1)
    have hΔ : Δ = d0 + d1 := by
      simp [Δ, d0, d1, meanGap, Fin.sum_univ_two]
      ring
    have hΔpos : 0 < Δ := by simpa [Δ] using hgap_pos
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hc00 : 0 ≤ c0 := by dsimp [c0]; linarith [(h.1 0).1, (h.2.1 0).1]
    have hc01 : c0 ≤ 1 := by dsimp [c0]; linarith [(h.1 0).2, (h.2.1 0).2]
    have hc10 : 0 ≤ c1 := by dsimp [c1]; linarith [(h.1 1).1, (h.2.1 1).1]
    have hc11 : c1 ≤ 1 := by dsimp [c1]; linarith [(h.1 1).2, (h.2.1 1).2]
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have ha2 : a ≤ 1 / 2 := by
      dsimp [a]
      have hv0 : 0 ≤ c0 + c1 := by linarith
      have hv2 : c0 + c1 ≤ 2 := by linarith
      have habs : |1 - (c0 + c1)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hv2], by linarith [hv0]⟩
      linarith
    have hH : homogenizedProductTV p q = Δ / 2 + Δ * a := by
      rw [homogenizedProductTV_two_formula h]
      have hmid : ((p 0 + q 0) / 2) + ((p 1 + q 1) / 2) = c0 + c1 := rfl
      rw [show meanGap p q = Δ by rfl, hmid]
      have habs : |Δ / 2 - Δ * (c0 + c1) / 2| = Δ * a := by
        dsimp [a]
        have hi : Δ / 2 - Δ * (c0 + c1) / 2 = Δ * (1 - (c0 + c1)) / 2 := by ring
        rw [hi, abs_div, abs_mul, abs_of_nonneg (le_of_lt hΔpos),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [habs]
    have hxid : Δ * x = |d0 - d1| / 2 := by
      dsimp [x]
      field_simp [ne_of_gt hΔpos]
    have hg : g = d0 * c1 + d1 * c0 := by
      dsimp [g, d0, d1, c0, c1]
      ring
    have hdev : |g - Δ * (c0 + c1) / 2| ≤ Δ * x * (1 - 2 * a) := by
      have hmid := midpoint_product_deviation_bound
        (d0 := d0) (d1 := d1) hc00 hc01 hc10 hc11
      rw [← hg, ← hΔ] at hmid
      calc
        |g - Δ * (c0 + c1) / 2| ≤
            |d0 - d1| / 2 * (1 - |1 - (c0 + c1)|) := hmid
        _ = Δ * x * (1 - 2 * a) := by
          rw [← hxid]
          dsimp [a]
          ring
    have hcenterLower : Δ * a - Δ * x * (1 - 2 * a) ≤ |Δ / 2 - g| := by
      have hbase : |Δ / 2 - Δ * (c0 + c1) / 2| = Δ * a := by
        dsimp [a]
        have hi : Δ / 2 - Δ * (c0 + c1) / 2 = Δ * (1 - (c0 + c1)) / 2 := by ring
        rw [hi, abs_div, abs_mul, abs_of_nonneg (le_of_lt hΔpos),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have htriangle := abs_add_le (Δ / 2 - g) (g - Δ * (c0 + c1) / 2)
      have heq : (Δ / 2 - g) + (g - Δ * (c0 + c1) / 2) =
          Δ / 2 - Δ * (c0 + c1) / 2 := by ring
      rw [heq, hbase] at htriangle
      linarith [hdev]
    have hV := productTV_two_max_lower_bound h
    rw [show meanGap p q = Δ by rfl, show p 0 * p 1 - q 0 * q 1 = g by rfl,
      show (p 0 - q 0) - (p 1 - q 1) = d0 - d1 by rfl] at hV

    have hcenter :
        Δ * (a - x * (1 - 2 * a)) ≤ |Δ / 2 - g| := by
      calc
        Δ * (a - x * (1 - 2 * a)) = Δ * a - Δ * x * (1 - 2 * a) := by ring
        _ ≤ |Δ / 2 - g| := hcenterLower

    have hmax :
        Δ * max (a - x * (1 - 2 * a)) x ≤
          max |Δ / 2 - g| (|d0 - d1| / 2) := by
      by_cases hax : a - x * (1 - 2 * a) ≤ x
      · calc
          Δ * max (a - x * (1 - 2 * a)) x = Δ * x := by
            rw [max_eq_right hax]
          _ = |d0 - d1| / 2 := hxid
          _ ≤ max |Δ / 2 - g| (|d0 - d1| / 2) := le_max_right _ _
      · have hxa : x ≤ a - x * (1 - 2 * a) := le_of_not_ge hax
        rw [max_eq_left hxa]
        exact hcenter.trans (le_max_left _ _)

    have hscalar := scalar_homogenization_comparison ha0 ha2 hx
    calc
      (8 / 9 : ℝ) * homogenizedProductTV p q =
          Δ * ((8 / 9 : ℝ) * (1 / 2 + a)) := by rw [hH]; ring
      _ ≤ Δ * (1 / 2 + max (a - x * (1 - 2 * a)) x) :=
        mul_le_mul_of_nonneg_left hscalar (le_of_lt hΔpos)
      _ = Δ / 2 + Δ * max (a - x * (1 - 2 * a)) x := by ring
      _ ≤ Δ / 2 + max |Δ / 2 - g| (|d0 - d1| / 2) := by
        calc
          Δ / 2 + Δ * max (a - x * (1 - 2 * a)) x =
              Δ * max (a - x * (1 - 2 * a)) x + Δ / 2 := by ring
          _ ≤ max |Δ / 2 - g| (|d0 - d1| / 2) + Δ / 2 :=
            by nlinarith [hmax]
          _ = Δ / 2 + max |Δ / 2 - g| (|d0 - d1| / 2) := by ring
      _ ≤ productTV p q := hV

/-- The unrestricted two-coordinate `8/9` bound follows from the ordered
case by the mean-preserving order reduction. -/
theorem eightNinthsHomogenizationBound_two :
    EightNinthsHomogenizationBound 2 := by
  apply eightNinthsHomogenizationBound_of_ordered
  intro p q hp hq hqp
  apply homogenization_bound_two_ordered
  rw [admissiblePair_iff]
  intro i
  exact ⟨(hq i).1, hqp i, (hp i).2⟩

end

end PoissonBinomialComparison
