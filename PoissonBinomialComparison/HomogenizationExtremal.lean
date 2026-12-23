import PoissonBinomialComparison.TwoDimensional
import Mathlib.Tactic.FieldSimp

/-!
# The two-coordinate extreme-threshold constant

The simplified rational function is the paper's `R₂(z)` after cancelling
`1 - z` (the original formula applies for `z < 1`). These elementary facts
do not establish the product homogenization inequality.
-/

namespace PoissonBinomialComparison

noncomputable section

/-- The continuously extended two-coordinate extreme-threshold ratio. -/
def twoCoordinateExtremeRatio (z : ℝ) : ℝ :=
  1 / ((1 + z) * (1 - z / 2))

/-- This is the paper's original formula on its stated domain. -/
theorem twoCoordinateExtremeRatio_eq_original {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    twoCoordinateExtremeRatio z = (1 - z) / ((1 - z ^ 2) * (1 - z / 2)) := by
  have h1 : 1 + z ≠ 0 := by linarith
  have h2 : 1 - z / 2 ≠ 0 := by linarith
  have h3 : 1 - z ^ 2 ≠ 0 := by nlinarith [sq_nonneg z]
  dsimp [twoCoordinateExtremeRatio]
  field_simp
  ring

/-- Its minimum on `[0,1]` is at least `8/9`. -/
theorem eight_ninths_le_twoCoordinateExtremeRatio {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (8 : ℝ) / 9 ≤ twoCoordinateExtremeRatio z := by
  have h1 : 0 < 1 + z := by linarith
  have h2 : 0 < 1 - z / 2 := by linarith
  have hd : 0 < (1 + z) * (1 - z / 2) := mul_pos h1 h2
  rw [twoCoordinateExtremeRatio, le_div_iff₀ hd]
  nlinarith [sq_nonneg (z - 1 / 2)]

/-- The lower bound is attained at `z = 1/2`. -/
theorem twoCoordinateExtremeRatio_half :
    twoCoordinateExtremeRatio (1 / 2) = 8 / 9 := by
  norm_num [twoCoordinateExtremeRatio]

end

end PoissonBinomialComparison
