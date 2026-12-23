import PoissonBinomialComparison.TwoDimensional
import Mathlib.Data.Fintype.Pi

/-!
# Contraction by a finite stochastic kernel

The finite signed-mass inequality and the Boolean product kernels give the
data-processing step in the ordered-coordinate reduction. They do not by
themselves establish the homogenization comparison.
-/

namespace PoissonBinomialComparison

open scoped BigOperators
open Finset

/-- A nonnegative row-stochastic matrix contracts the `ℓ¹` norm of a finite
signed mass. No normalization or sign condition on the input is required. -/
theorem finiteKernel_l1_contraction {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (K : α → β → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1) :
    (∑ y, |∑ x, f x * K x y|) ≤ ∑ x, |f x| := by
  classical
  calc
    (∑ y, |∑ x, f x * K x y|) ≤ ∑ y, ∑ x, |f x| * K x y := by
      apply sum_le_sum
      intro y hy
      calc
        |∑ x, f x * K x y| ≤ ∑ x, |f x * K x y| :=
          abs_sum_le_sum_abs _ _
        _ = ∑ x, |f x| * K x y := by
          apply sum_congr rfl
          intro x hx
          rw [abs_mul, abs_of_nonneg (hK x y)]
    _ = ∑ x, |f x| := by
      rw [sum_comm]
      simp_rw [← mul_sum]
      simp [hrow]

/-- The corresponding half-`ℓ¹` distance between two finite mass functions
cannot increase when both pass through the same stochastic kernel. -/
theorem finiteKernel_totalVariation_contraction {α β : Type*}
    [Fintype α] [Fintype β] (p q : α → ℝ) (K : α → β → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1) :
    (∑ y, |(∑ x, p x * K x y) - ∑ x, q x * K x y|) / 2 ≤
      (∑ x, |p x - q x|) / 2 := by
  have h := finiteKernel_l1_contraction (fun x ↦ p x - q x) K hK hrow
  simp_rw [sub_mul, sum_sub_distrib] at h
  linarith

/-- Keep the input bit with probability `t`, otherwise replace it by an
independent Bernoulli bit with success parameter `q`. -/
def bernoulliResamplingKernel (q t : ℝ) (x y : Bool) : ℝ :=
  let success := (if x then t else 0) + (1 - t) * q
  if y then success else 1 - success

theorem bernoulliResamplingKernel_nonneg {q t : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x y : Bool) : 0 ≤ bernoulliResamplingKernel q t x y := by
  have h₁ : 0 ≤ (1 - t) * q := mul_nonneg (by linarith) hq0
  have h₂ : 0 ≤ (1 - t) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  cases x <;> cases y <;> simp [bernoulliResamplingKernel] <;> nlinarith

theorem bernoulliResamplingKernel_row_sum (q t : ℝ) (x : Bool) :
    ∑ y, bernoulliResamplingKernel q t x y = 1 := by
  rw [Fintype.sum_bool]
  simp [bernoulliResamplingKernel]

/-- Applying the channel to Bernoulli `p` gives Bernoulli `q + t * (p-q)`.
In particular, it fixes Bernoulli `q`. -/
theorem bernoulliResamplingKernel_success (p q t : ℝ) :
    (∑ x : Bool, (if x then p else 1 - p) * bernoulliResamplingKernel q t x true) =
      q + t * (p - q) := by
  rw [Fintype.sum_bool]
  simp [bernoulliResamplingKernel]
  ring

theorem bernoulliResamplingKernel_output (p q t : ℝ) (y : Bool) :
    (∑ x : Bool, (if x then p else 1 - p) * bernoulliResamplingKernel q t x y) =
      (if y then q + t * (p - q) else 1 - (q + t * (p - q))) := by
  cases y <;> rw [Fintype.sum_bool] <;> simp [bernoulliResamplingKernel] <;> ring

/-- Bernoulli product weights using Boolean outcome vectors. -/
def booleanProductWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

/-- The product of the independent coordinate resampling channels. -/
def booleanProductKernel {ι : Type*} [Fintype ι] (q t : ι → ℝ)
    (x y : ι → Bool) : ℝ :=
  ∏ i, bernoulliResamplingKernel (q i) (t i) (x i) (y i)

theorem booleanProductKernel_nonneg {ι : Type*} [Fintype ι] {q t : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (x y : ι → Bool) :
    0 ≤ booleanProductKernel q t x y := by
  apply prod_nonneg
  intro i hi
  exact bernoulliResamplingKernel_nonneg (hq0 i) (hq1 i) (ht0 i) (ht1 i) _ _

theorem booleanProductKernel_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q t : ι → ℝ) (x : ι → Bool) : ∑ y, booleanProductKernel q t x y = 1 := by
  classical
  unfold booleanProductKernel
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro i hi
  exact bernoulliResamplingKernel_row_sum _ _ _

/-- The product channel maps the `p` product to the product with transformed
parameters, independently in each coordinate. -/
theorem booleanProductKernel_output {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q t : ι → ℝ) (y : ι → Bool) :
    (∑ x, booleanProductWeight p x * booleanProductKernel q t x y) =
      booleanProductWeight (fun i ↦ q i + t i * (p i - q i)) y := by
  classical
  unfold booleanProductWeight booleanProductKernel
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    (if b then p i else 1 - p i) * bernoulliResamplingKernel (q i) (t i) b (y i))]
  apply prod_congr rfl
  intro i hi
  exact bernoulliResamplingKernel_output (p i) (q i) (t i) (y i)

/-- Half-`ℓ¹` distance between Boolean representations of Bernoulli products. -/
noncomputable def booleanProductTV {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℝ) : ℝ :=
  (∑ x : ι → Bool, |booleanProductWeight p x - booleanProductWeight q x|) / 2

/-- Coordinatewise resampling fixes the `q` product and cannot increase the
product distance. This statement uses Boolean outcome vectors. -/
theorem booleanProductTV_resampling_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q t : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) :
    booleanProductTV (fun i ↦ q i + t i * (p i - q i)) q ≤ booleanProductTV p q := by
  have h := finiteKernel_totalVariation_contraction
    (booleanProductWeight p) (booleanProductWeight q) (booleanProductKernel q t)
    (booleanProductKernel_nonneg hq0 hq1 ht0 ht1) (booleanProductKernel_row_sum q t)
  simp_rw [booleanProductKernel_output] at h
  simpa [booleanProductTV] using h

end PoissonBinomialComparison
