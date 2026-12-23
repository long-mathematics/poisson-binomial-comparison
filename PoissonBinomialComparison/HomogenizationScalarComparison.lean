import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A scalar inequality for the two-coordinate homogenization bound

This algebraic estimate is independent of probability and supplies the final
one-variable comparison in the dimension-two argument.
-/

namespace PoissonBinomialComparison

/-- For `0 ≤ a ≤ 1/2`, the maximum of the two affine expressions is large
enough to yield the sharp `8/9` scalar comparison. -/
theorem scalar_homogenization_comparison {a x : ℝ}
    (ha0 : 0 ≤ a) (ha2 : a ≤ 1 / 2) (_hx : 0 ≤ x) :
    (8 / 9 : ℝ) * (1 / 2 + a) ≤
      1 / 2 + max (a - x * (1 - 2 * a)) x := by
  have hc : 0 ≤ 1 - 2 * a := by linarith
  have hden : 0 < 2 * (1 - a) := by linarith
  have ha1 : 0 < 1 - a := by linarith
  let r : ℝ := a / (2 * (1 - a))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcross : a - r * (1 - 2 * a) = r := by
    dsimp [r]
    field_simp [ne_of_gt hden, ne_of_gt ha1]
    ring
  have hmax : r ≤ max (a - x * (1 - 2 * a)) x := by
    by_cases hxr : r ≤ x
    · exact hxr.trans (le_max_right _ _)
    · have hxr' : x ≤ r := le_of_not_ge hxr
      have hleft : r ≤ a - x * (1 - 2 * a) := by
        rw [← hcross]
        nlinarith [mul_le_mul_of_nonneg_right hxr' hc]
      exact hleft.trans (le_max_left _ _)
  have hratio : 1 / 2 + r = 1 / (2 * (1 - a)) := by
    dsimp [r]
    field_simp [ne_of_gt hden, ne_of_gt ha1]
    ring
  have hcompare :
      (8 / 9 : ℝ) * (1 / 2 + a) ≤ 1 / (2 * (1 - a)) := by
    rw [le_div_iff₀ hden]
    have hsquare : 0 ≤ (4 * a - 1) ^ 2 := sq_nonneg (4 * a - 1)
    nlinarith [hsquare]
  calc
    (8 / 9 : ℝ) * (1 / 2 + a) ≤ 1 / (2 * (1 - a)) := hcompare
    _ = 1 / 2 + r := hratio.symm
    _ ≤ 1 / 2 + max (a - x * (1 - 2 * a)) x := by linarith [hmax]

end PoissonBinomialComparison
