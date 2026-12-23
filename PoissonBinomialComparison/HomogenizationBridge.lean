import PoissonBinomialComparison.HomogenizationKernel
import PoissonBinomialComparison.HomogenizationOrder
import PoissonBinomialComparison.TotalVariation

/-!
# Boolean and subset representations of product total variation

This file identifies the Boolean-outcome representation used by the resampling
kernel with the repository's successful-coordinate subset representation. It
then proves the mean-preserving ordered reduction for product total variation.
-/

namespace PoissonBinomialComparison

open scoped BigOperators
open Finset

noncomputable section

/-- The set of coordinates at which a Boolean outcome is successful. -/
def booleanVectorSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ x i = true

/-- Boolean outcome vectors and finite coordinate subsets are equivalent. -/
def booleanVectorFinsetEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (ι → Bool) ≃ Finset ι where
  toFun := booleanVectorSupport
  invFun A i := if i ∈ A then true else false
  left_inv x := by
    funext i
    cases hx : x i <;> simp [booleanVectorSupport, hx]
  right_inv A := by
    ext i
    simp [booleanVectorSupport]

/-- A Boolean product weight equals the successful-coordinate subset weight. -/
theorem booleanProductWeight_eq_bernoulliWeight {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (x : ι → Bool) :
    booleanProductWeight p x =
      bernoulliWeight p Finset.univ (booleanVectorSupport x) := by
  classical
  have hcomp :
      (Finset.univ : Finset ι) \ booleanVectorSupport x =
        Finset.univ.filter fun i ↦ x i = false := by
    ext i
    simp [booleanVectorSupport]
  have htrue :
      (∏ i ∈ booleanVectorSupport x, p i) =
        ∏ i ∈ Finset.univ, if x i = true then p i else 1 := by
    rw [booleanVectorSupport, Finset.prod_filter]
  have hfalse :
      Finset.prod ((Finset.univ : Finset ι) \ booleanVectorSupport x)
          (fun i ↦ (1 : ℝ) - p i) =
        Finset.prod Finset.univ (fun i ↦ if x i = false then (1 : ℝ) - p i else 1) := by
    rw [hcomp, Finset.prod_filter]
  unfold booleanProductWeight bernoulliWeight
  rw [htrue, hfalse, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases x i <;> simp

/-- Boolean and subset encodings give the same finite product total variation. -/
theorem booleanProductTV_eq_productTV {n : ℕ} (p q : Fin n → ℝ) :
    booleanProductTV p q = productTV p q := by
  classical
  have hsum :
      (∑ x : Fin n → Bool,
        |booleanProductWeight p x - booleanProductWeight q x|) =
        ∑ A : Finset (Fin n),
          |bernoulliWeight p Finset.univ A - bernoulliWeight q Finset.univ A| := by
    exact Fintype.sum_equiv booleanVectorFinsetEquiv
      (fun x ↦ |booleanProductWeight p x - booleanProductWeight q x|)
      (fun A ↦ |bernoulliWeight p Finset.univ A - bernoulliWeight q Finset.univ A|)
      (fun x ↦ by
        simp [booleanVectorFinsetEquiv, booleanProductWeight_eq_bernoulliWeight])
  rw [booleanProductTV, productTV, hsum, Finset.powerset_univ]

/-- Any pair of valid Bernoulli parameter vectors with positive mean gap can
be replaced by a coordinatewise ordered pair with the same two means and no
larger product total variation. This theorem combines the positive-gap
scaling construction with contraction of the coordinatewise resampling kernel.
-/
theorem exists_ordered_productTV_reduction {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hgap : 0 < ∑ i, (p i - q i)) :
    ∃ p' : Fin n → ℝ,
      (∀ i, q i ≤ p' i) ∧
      (∀ i, 0 ≤ p' i ∧ p' i ≤ 1) ∧
      (∑ i, p' i = ∑ i, p i) ∧
      productTV p' q ≤ productTV p q := by
  obtain ⟨t, p', ht_pos, ht_le, hpform, hpbound, hsum⟩ :=
    exists_mean_preserving_scaled_positive_gaps p q hp hq hgap
  let s : Fin n → ℝ := fun i ↦ if 0 < p i - q i then t else 0
  have hs_nonneg : ∀ i, 0 ≤ s i := by
    intro i
    dsimp [s]
    split_ifs
    · exact le_of_lt ht_pos
    · norm_num
  have hs_le_one : ∀ i, s i ≤ 1 := by
    intro i
    dsimp [s]
    split_ifs
    · exact ht_le
    · norm_num
  have hparam : ∀ i, q i + s i * (p i - q i) = p' i := by
    intro i
    calc
      q i + s i * (p i - q i) = q i + t * max (p i - q i) 0 := by
        dsimp [s]
        by_cases hi : 0 < p i - q i
        · rw [ite_eq_left hi, max_eq_left (le_of_lt hi)]
        · have hi' : p i - q i ≤ 0 := le_of_not_gt hi
          rw [ite_eq_right hi, max_eq_right hi']
          simp
      _ = p' i := (hpform i).symm
  have htv_bool : booleanProductTV p' q ≤ booleanProductTV p q := by
    have htv := booleanProductTV_resampling_le p q s
      (fun i ↦ (hq i).1) (fun i ↦ (hq i).2) hs_nonneg hs_le_one
    rw [show p' = fun i ↦ q i + s i * (p i - q i) from
      funext fun i ↦ (hparam i).symm]
    exact htv
  have htv : productTV p' q ≤ productTV p q := by
    rw [← booleanProductTV_eq_productTV p' q,
      ← booleanProductTV_eq_productTV p q]
    exact htv_bool
  refine ⟨p', ?_, ?_, hsum, htv⟩
  · intro i
    exact (hpbound i).1
  · intro i
    exact ⟨le_trans (hq i).1 (hpbound i).1, (hpbound i).2⟩

end

end PoissonBinomialComparison
