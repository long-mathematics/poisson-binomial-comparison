import PoissonBinomialComparison.TwoDimensionalEquality
import PoissonBinomialComparison.Homogenization
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

/-!
# A checked sharpness family for Bernoulli homogenization

This standalone file formalizes the explicit two-coordinate example showing
that the constant in Bernoulli homogenization cannot exceed `8/9`. It proves
that a sequence of actual product-TV ratios tends to `8/9`; it does not prove
the universal lower bound `V ≥ (8/9) H`.
-/

namespace PoissonBinomialComparison

noncomputable section

def sharpnessLower (i : Fin 2) : ℝ := if i = 0 then 0 else 1 / 2

def sharpnessUpper (ε : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 2 * ε / 3 else 1 / 2 + ε / 3

def pooledLower (_i : Fin 2) : ℝ := 1 / 4

def pooledUpper (ε : ℝ) (_i : Fin 2) : ℝ := 1 / 4 + ε / 2

private theorem sharpness_gap (ε : ℝ) :
    meanGap (sharpnessUpper ε) sharpnessLower = ε := by
  simp [meanGap, Fin.sum_univ_two, sharpnessUpper, sharpnessLower]
  ring

private theorem pooled_gap (ε : ℝ) :
    meanGap (pooledUpper ε) pooledLower = ε := by
  simp [meanGap, pooledUpper, pooledLower]
  ring

private theorem sharpness_pair_admissible {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    AdmissiblePair (sharpnessUpper ε) sharpnessLower := by
  rw [admissiblePair_iff]
  intro i
  fin_cases i <;> simp [sharpnessUpper, sharpnessLower] <;> constructor <;> nlinarith

private theorem pooled_pair_admissible {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    AdmissiblePair (pooledUpper ε) pooledLower := by
  rw [admissiblePair_iff]
  intro i
  simp [pooledUpper, pooledLower]
  constructor <;> nlinarith

/-- Both vectors in the sparse example are valid Bernoulli parameter vectors. -/
theorem sharpness_parameters_valid {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ValidParameters (sharpnessUpper ε) ∧ ValidParameters sharpnessLower := by
  have h := sharpness_pair_admissible hε0 hε1
  exact ⟨h.1, h.2.1⟩

/-- Both vectors in the pooled example are valid Bernoulli parameter vectors. -/
theorem pooled_parameters_valid {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ValidParameters (pooledUpper ε) ∧ ValidParameters pooledLower := by
  have h := pooled_pair_admissible hε0 hε1
  exact ⟨h.1, h.2.1⟩

/-- The mean of the sparse upper vector is the pooled Bernoulli parameter. -/
theorem parameterMean_sharpnessUpper (ε : ℝ) :
    parameterMean (sharpnessUpper ε) = 1 / 4 + ε / 2 := by
  simp [parameterMean, Fin.sum_univ_two, sharpnessUpper]
  ring

/-- The mean of the sparse lower vector is the pooled Bernoulli parameter. -/
theorem parameterMean_sharpnessLower :
    parameterMean sharpnessLower = 1 / 4 := by
  norm_num [parameterMean, Fin.sum_univ_two, sharpnessLower]

/-- The explicit pooled pair is exactly the homogenization used in the theorem. -/
theorem sharpness_homogenizedProductTV_eq (ε : ℝ) :
    homogenizedProductTV (sharpnessUpper ε) sharpnessLower =
      productTV (pooledUpper ε) pooledLower := by
  rw [homogenizedProductTV, parameterMean_sharpnessUpper,
    parameterMean_sharpnessLower]
  rfl

/-- The original heterogeneous product TV is exactly `2 ε / 3`. -/
theorem sharpness_productTV (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    productTV (sharpnessUpper ε) sharpnessLower = 2 * ε / 3 := by
  have hprod : sharpnessUpper ε 0 * sharpnessUpper ε 1 -
      sharpnessLower 0 * sharpnessLower 1 = ε / 3 + 2 * ε ^ 2 / 9 := by
    simp [sharpnessUpper, sharpnessLower]
    ring
  rw [productTV_two_eq_abs (sharpness_pair_admissible hε0 hε1), sharpness_gap, hprod]
  simp [sharpnessUpper, sharpnessLower]
  have hfirst : 0 ≤ 2 * ε / 3 - (ε / 3 + 2 * ε ^ 2 / 9) := by
    have hmul : 0 ≤ ε * (3 - 2 * ε) := mul_nonneg hε0 (by linarith)
    nlinarith
  have hsq : 0 ≤ 2 * ε ^ 2 / 9 := by positivity
  rw [abs_of_nonneg hfirst, abs_of_nonneg hsq]
  ring

/-- The homogenized product TV is exactly `3 ε / 4 - ε² / 4`. -/
theorem pooled_productTV (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    productTV (pooledUpper ε) pooledLower = 3 * ε / 4 - ε ^ 2 / 4 := by
  have hprod : pooledUpper ε 0 * pooledUpper ε 1 -
      pooledLower 0 * pooledLower 1 = ε / 4 + ε ^ 2 / 4 := by
    simp [pooledUpper, pooledLower]
    ring
  rw [productTV_two_eq_abs (pooled_pair_admissible hε0 hε1), pooled_gap, hprod]
  simp only [pooledUpper, pooledLower]
  have hdiff : 0 ≤ ε / 2 - (ε / 4 + ε ^ 2 / 4) := by
    have hmul : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (sub_nonneg.mpr hε1)
    nlinarith
  have hdiff' : 0 ≤ (1 / 4 + ε / 2 - 1 / 4) - (ε / 4 + ε ^ 2 / 4) := by
    nlinarith [hdiff]
  rw [abs_of_nonneg hdiff']
  ring

/-- Exact ratio for every positive perturbation smaller than one. -/
theorem sharpness_homogenizedProductTV_pos (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < homogenizedProductTV (sharpnessUpper ε) sharpnessLower := by
  rw [sharpness_homogenizedProductTV_eq, pooled_productTV ε (le_of_lt hε0) (le_of_lt hε1)]
  have hmul : 0 < ε * (3 - ε) := mul_pos hε0 (by linarith)
  nlinarith

/-- The heterogeneous-to-homogenized ratio is exact along the example. -/
theorem sharpness_ratio (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    productTV (sharpnessUpper ε) sharpnessLower /
        homogenizedProductTV (sharpnessUpper ε) sharpnessLower = 8 / (9 - 3 * ε) := by
  have hε0' : 0 ≤ ε := le_of_lt hε0
  have hε1' : ε ≤ 1 := le_of_lt hε1
  rw [sharpness_homogenizedProductTV_eq, sharpness_productTV ε hε0' hε1',
    pooled_productTV ε hε0' hε1']
  have hden : 0 < 3 * ε / 4 - ε ^ 2 / 4 := by
    have hmul : 0 < ε * (3 - ε) := mul_pos hε0 (by linarith)
    nlinarith
  have hsmall : 0 < 3 - ε := by linarith
  have he : ε ≠ 0 := ne_of_gt hε0
  have hfactor : 3 * ε / 4 - ε ^ 2 / 4 = ε * (3 - ε) / 4 := by ring
  rw [hfactor]
  calc
    (2 * ε / 3) / (ε * (3 - ε) / 4) = 8 / (3 * (3 - ε)) := by
      field_simp [he, ne_of_gt hsmall]
      ; ring
    _ = 8 / (9 - 3 * ε) := by congr 1; ring

def sharpnessGapSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem sharpnessGapSeq_pos (n : ℕ) : 0 < sharpnessGapSeq n := by
  simp only [sharpnessGapSeq]
  positivity

private theorem sharpnessGapSeq_lt_one (n : ℕ) : sharpnessGapSeq n < 1 := by
  simp only [sharpnessGapSeq]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2
  nlinarith

private theorem sharpnessGapSeq_tendsto_zero :
    Tendsto sharpnessGapSeq atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)
  convert h using 1
  · funext n
    simp [sharpnessGapSeq, Nat.cast_add, one_div]
    ; ring

/-- The explicit family approaches `8/9`, proving sharpness of any universal
lower constant for product TV under Bernoulli homogenization. -/
theorem sharpness_ratio_tendsto_eight_ninths :
    Tendsto
      (fun n : ℕ =>
        productTV (sharpnessUpper (sharpnessGapSeq n)) sharpnessLower /
          homogenizedProductTV (sharpnessUpper (sharpnessGapSeq n)) sharpnessLower)
      atTop (𝓝 (8 / 9)) := by
  have hden : ContinuousAt (fun ε : ℝ => 9 - 3 * ε) 0 :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have hcont : ContinuousAt (fun ε : ℝ => 8 / (9 - 3 * ε)) 0 :=
    continuousAt_const.div₀ hden (by norm_num)
  have hseq : Tendsto (fun n : ℕ => 8 / (9 - 3 * sharpnessGapSeq n))
      atTop (𝓝 (8 / 9)) := by
    simpa [Function.comp_def] using hcont.tendsto.comp sharpnessGapSeq_tendsto_zero
  have hEq :
      (fun n : ℕ =>
        productTV (sharpnessUpper (sharpnessGapSeq n)) sharpnessLower /
          homogenizedProductTV (sharpnessUpper (sharpnessGapSeq n)) sharpnessLower) =
        (fun n : ℕ => 8 / (9 - 3 * sharpnessGapSeq n)) := by
    funext n
    exact sharpness_ratio (sharpnessGapSeq n) (sharpnessGapSeq_pos n)
      (sharpnessGapSeq_lt_one n)
  rw [hEq]
  exact hseq

/-- Any coefficient that works uniformly for every valid two-coordinate pair
is at most `8/9`. This is the sharpness consequence of the explicit family. -/
theorem any_uniform_twoCoordinate_coefficient_le_eight_ninths (c : ℝ)
    (hbound : ∀ p q : Fin 2 → ℝ, ValidParameters p → ValidParameters q →
      c * homogenizedProductTV p q ≤ productTV p q) :
    c ≤ 8 / 9 := by
  have hratio_lower : ∀ n : ℕ,
      c ≤ productTV (sharpnessUpper (sharpnessGapSeq n)) sharpnessLower /
        homogenizedProductTV (sharpnessUpper (sharpnessGapSeq n)) sharpnessLower := by
    intro n
    have hε0 := sharpnessGapSeq_pos n
    have hε1 := sharpnessGapSeq_lt_one n
    have hvalid := sharpness_parameters_valid (le_of_lt hε0) (le_of_lt hε1)
    have hH := sharpness_homogenizedProductTV_pos (sharpnessGapSeq n) hε0 hε1
    have hineq := hbound _ _ hvalid.1 hvalid.2
    exact (le_div_iff₀ hH).2 hineq
  exact ge_of_tendsto sharpness_ratio_tendsto_eight_ninths
    (Eventually.of_forall hratio_lower)

end

end PoissonBinomialComparison
