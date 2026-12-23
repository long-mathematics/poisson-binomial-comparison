import RealRooted.WeightedSum
import RealRooted.GarloffWagner.KreinExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial

namespace DeletionMixtureAudit

noncomputable section

def bernoulliFactor (p : ℝ) : ℝ[X] := C (1 - p) + C p * X

def bernoulliProduct {n : ℕ} (p : Fin n → ℝ) : ℝ[X] :=
  Finset.univ.prod fun i => bernoulliFactor (p i)

def bernoulliDeletion {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  (Finset.univ.erase i).prod fun j => bernoulliFactor (p j)

lemma bernoulliFactor_eq_C_mul_X_sub_C {p : ℝ} (hp : p ≠ 0) :
    bernoulliFactor p = C p * (X - C ((p - 1) / p)) := by
  have hscalar : 1 - p = -p * ((p - 1) / p) := by
    field_simp [hp]
    ring
  unfold bernoulliFactor
  rw [hscalar]
  simp only [map_neg, map_mul]
  ring

lemma bernoulliFactor_splits {p : ℝ} (_hp : 0 ≤ p) :
    (bernoulliFactor p).Splits := by
  by_cases hp0 : p = 0
  · simp [bernoulliFactor, hp0, Polynomial.Splits.one]
  · rw [bernoulliFactor_eq_C_mul_X_sub_C hp0]
    exact (Polynomial.Splits.X_sub_C _).C_mul p

lemma bernoulliFactor_hasPosLeadingCoeff {p : ℝ} (hp : 0 ≤ p) :
    RealRooted.HasPosLeadingCoeff (bernoulliFactor p) := by
  by_cases hp0 : p = 0
  · simpa [bernoulliFactor, hp0] using RealRooted.hasPosLeadingCoeff_one
  · rw [bernoulliFactor_eq_C_mul_X_sub_C hp0]
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    exact RealRooted.hasPosLeadingCoeff_C_mul hp_pos
      (RealRooted.hasPosLeadingCoeff_of_monic (monic_X_sub_C _))

lemma prod_splits {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ[X]) (hf : ∀ i ∈ s, (f i).Splits) : (s.prod f).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      apply (hf i (Finset.mem_insert_self i s)).mul
      apply ih
      intro j hj
      exact hf j (Finset.mem_insert_of_mem hj)

lemma prod_hasPosLeadingCoeff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ[X]) (hf : ∀ i ∈ s, RealRooted.HasPosLeadingCoeff (f i)) :
    RealRooted.HasPosLeadingCoeff (s.prod f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RealRooted.hasPosLeadingCoeff_one
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma bernoulliDeletion_splits {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (i : Fin n) : (bernoulliDeletion p i).Splits := by
  unfold bernoulliDeletion
  apply prod_splits
  intro j hj
  exact bernoulliFactor_splits (hp j)

lemma bernoulliDeletion_hasPosLeadingCoeff {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (i : Fin n) :
    RealRooted.HasPosLeadingCoeff (bernoulliDeletion p i) := by
  unfold bernoulliDeletion
  apply prod_hasPosLeadingCoeff
  intro j hj
  exact bernoulliFactor_hasPosLeadingCoeff (hp j)

lemma bernoulliDeletion_strictInterl {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (i : Fin n) :
    RealRooted.StrictInterl (bernoulliDeletion p i) (bernoulliProduct p) := by
  classical
  have hprod : bernoulliProduct p =
      bernoulliFactor (p i) * bernoulliDeletion p i := by
    unfold bernoulliProduct bernoulliDeletion
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  by_cases hi0 : p i = 0
  · have heq : bernoulliProduct p = bernoulliDeletion p i := by
      rw [hprod]
      simp [bernoulliFactor, hi0]
    rw [heq]
    exact RealRooted.StrictInterl.refl
      (bernoulliDeletion_hasPosLeadingCoeff p hp i).ne_zero
      (bernoulliDeletion_splits p hp i)
  · have hi_pos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hi0)
    have hsplit := bernoulliDeletion_splits p hp i
    have hpos := bernoulliDeletion_hasPosLeadingCoeff p hp i
    have hlinear := RealRooted.strictInterl_self_X_sub_C_mul hpos.ne_zero hsplit
      ((p i - 1) / p i)
    have hscaled := hlinear.C_mul_right hi_pos.ne'
    have heq : bernoulliProduct p =
        C (p i) * ((X - C ((p i - 1) / p i)) * bernoulliDeletion p i) := by
      rw [hprod, bernoulliFactor_eq_C_mul_X_sub_C hi0]
      ring
    rw [heq]
    exact hscaled

/-- Any nontrivial nonnegative mixture of single-factor deletions from a valid
Bernoulli product is strictly interlaced by the full product, hence is itself
nonzero and real-rooted. -/
theorem bernoulliDeletionMixture_strictInterl {n : ℕ}
    (p w : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i)
    (hwpos : ∃ i, 0 < w i) :
    RealRooted.StrictInterl
      (∑ i, C (w i) * bernoulliDeletion p i) (bernoulliProduct p) := by
  classical
  let l : List (ℝ × ℝ[X]) := List.ofFn fun i => (w i, bernoulliDeletion p i)
  have hweights : ∀ ap ∈ l, 0 ≤ ap.1 := by
    dsimp [l]
    rw [List.forall_mem_ofFn_iff]
    exact hw
  have hstrict : ∀ ap ∈ l,
      RealRooted.StrictInterl ap.2 (bernoulliProduct p) := by
    dsimp [l]
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact bernoulliDeletion_strictInterl p (fun j => (hp j).1) i
  have hpos : ∀ ap ∈ l, RealRooted.HasPosLeadingCoeff ap.2 := by
    dsimp [l]
    rw [List.forall_mem_ofFn_iff]
    intro i
    exact bernoulliDeletion_hasPosLeadingCoeff p (fun j => (hp j).1) i
  have hweight_pos : ∃ ap ∈ l, 0 < ap.1 := by
    rcases hwpos with ⟨i, hi⟩
    refine ⟨(w i, bernoulliDeletion p i), ?_, hi⟩
    simp only [l]
    simp only [List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hsum := RealRooted.StrictInterl.weightedSum_right_of_nonneg
    l (bernoulliProduct p) hweights hstrict hpos hweight_pos
  rw [RealRooted.weightedSum_ofFn] at hsum
  exact hsum

lemma bernoulliFactor_hasNonnegCoeffs {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    RealRooted.HasNonnegCoeffs (bernoulliFactor p) := by
  have hp0 : 0 ≤ p := hp.1
  have hp1 : p ≤ 1 := hp.2
  have hconst : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact (RealRooted.hasNonnegCoeffs_C hconst).add
    (RealRooted.hasNonnegCoeffs_C_mul hp0 RealRooted.hasNonnegCoeffs_X)

lemma bernoulliDeletion_hasNonnegCoeffs {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    RealRooted.HasNonnegCoeffs (bernoulliDeletion p i) := by
  unfold bernoulliDeletion
  apply RealRooted.hasNonnegCoeffs_finsetProd
  intro j hj
  exact bernoulliFactor_hasNonnegCoeffs (hp j)

lemma bernoulliFactor_eval_one (p : ℝ) : (bernoulliFactor p).eval 1 = 1 := by
  simp [bernoulliFactor]

lemma bernoulliDeletion_eval_one {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    (bernoulliDeletion p i).eval 1 = 1 := by
  unfold bernoulliDeletion
  rw [Polynomial.eval_prod]
  simp [bernoulliFactor_eval_one]

/-- A normalized nonnegative mixture of Bernoulli single-factor deletions has
nonnegative coefficients and total mass one at `X = 1`. -/
theorem bernoulliDeletionMixture_normalized {n : ℕ}
    (p w : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) :
    RealRooted.HasNonnegCoeffs
        (∑ i, C (w i) * bernoulliDeletion p i) ∧
      (∑ i, C (w i) * bernoulliDeletion p i).eval 1 = 1 := by
  constructor
  · apply RealRooted.hasNonnegCoeffs_finsetSum
    intro i hi
    exact RealRooted.hasNonnegCoeffs_C_mul (hw i)
      (bernoulliDeletion_hasNonnegCoeffs p hp i)
  · calc
      (∑ i, C (w i) * bernoulliDeletion p i).eval 1 = ∑ i, w i := by
        rw [Polynomial.eval_finsetSum]
        simp [bernoulliDeletion_eval_one]
      _ = 1 := hw_sum

lemma exists_pos_weight_of_normalized {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ∃ i, 0 < w i := by
  by_contra hnone
  have hw_nonpos : ∀ i, w i ≤ 0 := by
    intro i
    by_contra hnot
    exact hnone ⟨i, lt_of_not_ge hnot⟩
  have hw_zero : ∀ i, w i = 0 := fun i => le_antisymm (hw_nonpos i) (hw i)
  simp [hw_zero] at hw_sum

/-- The normalized deletion mixture has exactly the splitting,
nonnegative-coefficient, and value-at-one hypotheses used by Harper's
Bernoulli factorization theorem. -/
theorem bernoulliDeletionMixture_harperInputs {n : ℕ}
    (p w : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) :
    (∑ i, C (w i) * bernoulliDeletion p i).Splits ∧
      RealRooted.HasNonnegCoeffs (∑ i, C (w i) * bernoulliDeletion p i) ∧
      (∑ i, C (w i) * bernoulliDeletion p i).eval 1 = 1 := by
  have hwpos := exists_pos_weight_of_normalized w hw hw_sum
  have hstrict := bernoulliDeletionMixture_strictInterl p w hp hw hwpos
  have hnorm := bernoulliDeletionMixture_normalized p w hp hw hw_sum
  exact ⟨hstrict.1.2, hnorm.1, hnorm.2⟩

end
end DeletionMixtureAudit
