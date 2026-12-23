import PoissonBinomialComparison.TwoDimensional
import Mathlib.Tactic.FieldSimp

/-!
# An arithmetic step in the two-adjacent-atoms argument

The paper's discrete convexity proof treats the first integer step separately.
The identities below check that step only; they do not prove the adjacent-atom
lemma or the homogenization inequality.
-/

namespace PoissonBinomialComparison

/-- Exact identity used for the first discrete-convexity step. -/
theorem adjacentAtom_firstStep_identity {s : ℝ} (hs1 : s ≤ 1) :
    2 + 64 / (3 - s) ^ 2 - 18 / (2 - s) =
      2 * (1 - s) * (1 + s) ^ 2 / ((2 - s) * (3 - s) ^ 2) := by
  have h2 : 2 - s ≠ 0 := by linarith
  have h3 : 3 - s ≠ 0 := by linarith
  field_simp
  ring

/-- The first discrete-convexity step is nonnegative on the stated interval. -/
theorem adjacentAtom_firstStep_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 2 + 64 / (3 - s) ^ 2 - 18 / (2 - s) := by
  rw [adjacentAtom_firstStep_identity hs1]
  have h1 : 0 ≤ 1 - s := by linarith
  have h2 : 0 ≤ 2 - s := by linarith
  positivity

end PoissonBinomialComparison
