import PoissonBinomialComparison.TotalVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Total variation under Bernoulli homogenization

The unrestricted comparison is recorded as a proposition for each finite
dimension. This file proves only the direct base cases `n = 0` and `n = 1`;
it does not claim the all-dimensional `8/9` bound.
-/

namespace PoissonBinomialComparison

open scoped BigOperators

noncomputable section

/-- Arithmetic mean of a finite vector, with the empty vector assigned mean zero. -/
def parameterMean {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (∑ i, p i) / (n : ℝ)

/-- Total variation after replacing each Bernoulli vector by its constant-mean
vector. The mean is computed separately for each product law. -/
def homogenizedProductTV {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  productTV (fun _ : Fin n ↦ parameterMean p) (fun _ ↦ parameterMean q)

/-- The unrestricted sharp Bernoulli homogenization inequality in dimension `n`:
the original product distance is at least `8/9` of the distance after each
parameter vector is averaged separately. -/
def EightNinthsHomogenizationBound (n : ℕ) : Prop :=
  ∀ p q : Fin n → ℝ, ValidParameters p → ValidParameters q →
    (8 / 9 : ℝ) * homogenizedProductTV p q ≤ productTV p q

/-- The paper-level all-dimension claim, kept as a proposition until proved. -/
def AllDimensionalEightNinthsHomogenizationBound : Prop :=
  ∀ n : ℕ, EightNinthsHomogenizationBound n

/-- The strictness clause in the homogenization theorem, stated separately:
positive homogenized distance forces a strict `8/9` comparison. -/
def StrictEightNinthsHomogenizationBound (n : ℕ) : Prop :=
  ∀ p q : Fin n → ℝ, ValidParameters p → ValidParameters q →
    0 < homogenizedProductTV p q →
    (8 / 9 : ℝ) * homogenizedProductTV p q < productTV p q

/-- The paper's all-dimension strictness clause, kept as a proposition until
proved in general. -/
def AllDimensionalStrictEightNinthsHomogenizationBound : Prop :=
  ∀ n : ℕ, StrictEightNinthsHomogenizationBound n

/-- Equal parameter sums give identical homogenized laws, even if the original
coordinate vectors differ. -/
theorem homogenizedProductTV_eq_zero_of_meanGap_eq_zero {n : ℕ}
    (p q : Fin n → ℝ) (hgap : meanGap p q = 0) :
    homogenizedProductTV p q = 0 := by
  have hsum : (∑ i, p i) = ∑ i, q i := by
    unfold meanGap at hgap
    linarith
  have hmean : parameterMean p = parameterMean q := by
    unfold parameterMean
    rw [hsum]
  rw [homogenizedProductTV, hmean, productTV_self]

/-- The `8/9` inequality is immediate at zero mean gap: both homogenized
product laws are identical, without requiring `p = q`. -/
theorem eightNinthsHomogenizationBound_of_meanGap_eq_zero {n : ℕ}
    (p q : Fin n → ℝ) (hgap : meanGap p q = 0) :
    (8 / 9 : ℝ) * homogenizedProductTV p q ≤ productTV p q := by
  rw [homogenizedProductTV_eq_zero_of_meanGap_eq_zero p q hgap]
  simpa using productTV_nonneg p q

/-- In dimension zero both product laws have their sole empty outcome, so both
total-variation distances vanish. -/
theorem eightNinthsHomogenizationBound_zero :
    EightNinthsHomogenizationBound 0 := by
  intro p q hp hq
  simp [homogenizedProductTV, parameterMean, productTV, bernoulliWeight]

/-- In dimension one, averaging leaves each parameter unchanged, so the claimed
comparison follows from nonnegativity of total variation. -/
theorem eightNinthsHomogenizationBound_one :
    EightNinthsHomogenizationBound 1 := by
  intro p q hp hq
  have hpmean : (fun _ : Fin 1 ↦ parameterMean p) = p := by
    funext i
    fin_cases i
    simp [parameterMean]
  have hqmean : (fun _ : Fin 1 ↦ parameterMean q) = q := by
    funext i
    fin_cases i
    simp [parameterMean]
  change (8 / 9 : ℝ) * productTV (fun _ : Fin 1 ↦ parameterMean p)
    (fun _ ↦ parameterMean q) ≤ productTV p q
  rw [hpmean, hqmean]
  nlinarith [productTV_nonneg p q]

/-- In dimension one the strictness clause also follows, since homogenization
does not change either law. -/
theorem strictEightNinthsHomogenizationBound_one :
    StrictEightNinthsHomogenizationBound 1 := by
  intro p q hp hq hpos
  have hpmean : (fun _ : Fin 1 ↦ parameterMean p) = p := by
    funext i
    fin_cases i
    simp [parameterMean]
  have hqmean : (fun _ : Fin 1 ↦ parameterMean q) = q := by
    funext i
    fin_cases i
    simp [parameterMean]
  change 0 < productTV (fun _ : Fin 1 ↦ parameterMean p)
    (fun _ ↦ parameterMean q) at hpos
  change (8 / 9 : ℝ) * productTV (fun _ : Fin 1 ↦ parameterMean p)
    (fun _ ↦ parameterMean q) < productTV p q
  rw [hpmean, hqmean] at hpos ⊢
  nlinarith [hpos]

/-- A constant parameter vector is unchanged by averaging whenever the
dimension is positive. -/
theorem parameterMean_const {n : ℕ} (hn : 0 < n) (a : ℝ) :
    parameterMean (fun _ : Fin n ↦ a) = a := by
  simp [parameterMean, hn.ne']

/-- For homogeneous input laws in positive dimension, the strictness clause is
elementary: the homogenized distance equals the original distance. -/
theorem strict_eightNinths_homogenization_homogeneous {n : ℕ} (hn : 0 < n)
    {a b : ℝ}
    (hpos : 0 < productTV (fun _ : Fin n ↦ a) (fun _ : Fin n ↦ b)) :
    (8 / 9 : ℝ) * homogenizedProductTV
      (fun _ : Fin n ↦ a) (fun _ : Fin n ↦ b) <
      productTV (fun _ : Fin n ↦ a) (fun _ : Fin n ↦ b) := by
  rw [homogenizedProductTV,
    parameterMean_const hn a, parameterMean_const hn b]
  have hcoef : 0 < 1 - (8 / 9 : ℝ) := by norm_num
  have hgap := mul_pos hcoef hpos
  linarith

end

end PoissonBinomialComparison
