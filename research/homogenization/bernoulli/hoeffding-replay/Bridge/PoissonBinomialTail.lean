import PoissonBinomialComparison.Tail
import PoissonBinomialComparison.Homogenization
import PoissonBinomialComparison.Reflection
import TauCeti.Probability.Distributions.PoissonBinomial.Cdf
import TauCeti.Probability.Distributions.Binomial.Cdf
import PaperLib.Probability.Distributions.PoissonBinomialExtremal.HoeffdingBound

namespace PoissonBinomialComparison

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval
open Finset

noncomputable section

variable {n : ℕ}

def toUnitInterval (p : Fin n → ℝ) (hp : ValidParameters p) : Fin n → unitInterval :=
  fun i ↦ ⟨p i, hp i⟩

theorem poissonBinomialWeight_eq_bernoulliWeight
    (p : Fin n → ℝ) (hp : ValidParameters p) (A : Finset (Fin n)) :
    (TauCeti.Probability.poissonBinomialWeight (toUnitInterval p hp) A : ℝ) =
      bernoulliWeight p univ A := by
  simp [TauCeti.Probability.poissonBinomialWeight_def, toUnitInterval,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, Finset.compl_eq_univ_sdiff,
    bernoulliWeight]

theorem pbTail_succ_eq_one_sub_poissonBinomialMeasure_Iic
    (p : Fin n → ℝ) (hp : ValidParameters p) (k : ℕ) :
    pbTail p (k + 1) =
      1 - (TauCeti.Probability.poissonBinomialMeasure (toUnitInterval p hp)).real
        (Set.Iic k) := by
  classical
  let all : Finset (Finset (Fin n)) := univ.powerset
  have htail : pbTail p (k + 1) =
      ∑ A ∈ all.filter (fun A ↦ k < A.card), bernoulliWeight p univ A := by
    rw [pbTail, pbTailOn]
    simp only [Nat.succ_le_iff]
    rw [← Finset.sum_filter]
  have hcdf :
      (TauCeti.Probability.poissonBinomialMeasure (toUnitInterval p hp)).real (Set.Iic k) =
        ∑ A ∈ all.filter (fun A ↦ A.card ≤ k), bernoulliWeight p univ A := by
    rw [TauCeti.Probability.poissonBinomialMeasure_real_Iic]
    simp only [Finset.sum_filter]
    simp_rw [poissonBinomialWeight_eq_bernoulliWeight]
    rfl
  have htotal : ∑ A ∈ all, bernoulliWeight p univ A = 1 := by
    simpa [all] using sum_bernoulliWeight p univ
  have hsplit := Finset.sum_filter_add_sum_filter_not all (fun A ↦ k < A.card)
    (bernoulliWeight p univ)
  have hsplit' :
      ∑ A ∈ all, bernoulliWeight p univ A =
        (∑ A ∈ all.filter (fun A ↦ k < A.card), bernoulliWeight p univ A) +
        (∑ A ∈ all.filter (fun A ↦ A.card ≤ k), bernoulliWeight p univ A) := by
    simpa [Nat.not_lt] using hsplit.symm
  rw [htail, hcdf]
  linarith [htotal, hsplit']

theorem pbTail_le_constMean_of_mean_le_threshold
    (p : Fin n → ℝ) (hp : ValidParameters p) (hn : 0 < n) {k : ℕ}
    (hk : k < n) (hmean : (∑ i, p i) ≤ (k : ℝ)) :
    pbTail p (k + 1) ≤ pbTail (fun _ : Fin n ↦ parameterMean p) (k + 1) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_nonneg : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ ↦ (hp i).1
  have hmean_nonneg : 0 ≤ parameterMean p := by
    unfold parameterMean
    exact div_nonneg hsum_nonneg hnR.le
  have hmean_le_one : parameterMean p ≤ 1 := by
    unfold parameterMean
    apply (div_le_one hnR).2
    exact hmean.trans (by exact_mod_cast hk.le)
  let r : unitInterval := ⟨parameterMean p, ⟨hmean_nonneg, hmean_le_one⟩⟩
  have hpMean : ValidParameters (fun _ : Fin n ↦ parameterMean p) :=
    fun _ ↦ ⟨hmean_nonneg, hmean_le_one⟩
  have hsumCast :
      (∑ i : Fin n, (toUnitInterval p hp i : ℝ)) = ∑ i, p i := by
    simp [toUnitInterval]
  have hr : (r : ℝ) =
      (∑ i : Fin n, (toUnitInterval p hp i : ℝ)) / Fintype.card (Fin n) := by
    simp [r, parameterMean, hsumCast]
  have hSk :
      (∑ i : Fin n, (toUnitInterval p hp i : ℝ)) ≤ (k : ℝ) := by
    simpa [hsumCast] using hmean
  have hHoeffding :=
    ProbabilityTheory.binomial_real_Iic_le_poissonBinomial_real_Iic
      (ι := Fin n) (by simpa using hn) (by simpa using hk) (toUnitInterval p hp)
      (r := r) hr hSk
  have hconst :
      TauCeti.Probability.poissonBinomialMeasure (fun _ : Fin n ↦ r) =
        ProbabilityTheory.binomial (Fintype.card (Fin n)) r :=
    TauCeti.Probability.poissonBinomialMeasure_const (ι := Fin n) r
  have hrange : toUnitInterval (fun _ : Fin n ↦ parameterMean p) hpMean =
      fun _ : Fin n ↦ r := by
    funext i
    apply Subtype.ext
    rfl
  have htailP := pbTail_succ_eq_one_sub_poissonBinomialMeasure_Iic p hp k
  have htailMean :=
    pbTail_succ_eq_one_sub_poissonBinomialMeasure_Iic
      (fun _ : Fin n ↦ parameterMean p) hpMean k
  rw [hrange, hconst] at htailMean
  calc
    pbTail p (k + 1) =
        1 - (TauCeti.Probability.poissonBinomialMeasure (toUnitInterval p hp)).real
          (Set.Iic k) := htailP
    _ ≤ 1 - (ProbabilityTheory.binomial (Fintype.card (Fin n)) r).real (Set.Iic k) := by
      linarith [hHoeffding]
    _ = pbTail (fun _ : Fin n ↦ parameterMean p) (k + 1) := htailMean.symm

/-- The reflected Hoeffding comparison: if the mean lies at or above the
threshold, the heterogeneous upper tail dominates the homogeneous one. -/
theorem constMean_pbTail_le_of_threshold_le_mean
    (p : Fin n → ℝ) (hp : ValidParameters p) (hn : 0 < n) {k : ℕ}
    (hk : k < n) (hmean : ((k + 1 : ℕ) : ℝ) ≤ ∑ i, p i) :
    pbTail (fun _ : Fin n ↦ parameterMean p) (k + 1) ≤ pbTail p (k + 1) := by
  let pc : Fin n → ℝ := fun i ↦ 1 - p i
  have hpc : ValidParameters pc := by
    intro i
    dsimp [pc]
    constructor <;> linarith [(hp i).1, (hp i).2]
  have hk' : n - (k + 1) < n := by omega
  have hsum : ∑ i, pc i = (n : ℝ) - ∑ i, p i := by
    simp [pc, Finset.sum_sub_distrib]
  have hmean' : (∑ i, pc i) ≤ ((n - (k + 1) : ℕ) : ℝ) := by
    rw [hsum, Nat.cast_sub (by omega : k + 1 ≤ n)]
    exact sub_le_sub_left hmean _
  have hmeanpc : parameterMean pc = 1 - parameterMean p := by
    unfold parameterMean
    rw [hsum, sub_div, div_self (by exact_mod_cast hn.ne')]
  have hc := pbTail_le_constMean_of_mean_le_threshold pc hpc hn hk' hmean'
  have hidx : n + 1 - ((n - (k + 1)) + 1) = k + 1 := by omega
  have hvalid : (n - (k + 1)) + 1 ≤ n + 1 := by omega
  have hpcref := pbTail_complement p ((n - (k + 1)) + 1) hvalid
  have hmref := pbTail_complement (fun _ : Fin n ↦ parameterMean p)
    ((n - (k + 1)) + 1) hvalid
  rw [hidx] at hpcref hmref
  change pbTail (fun i ↦ 1 - p i) ((n - (k + 1)) + 1) = _ at hpcref
  rw [hmeanpc] at hc
  rw [hpcref, hmref] at hc
  linarith

/-- In the manuscript's straddling-means case, a maximizing homogeneous
threshold yields the stronger comparison `H ≤ V`. -/
theorem homogenizedProductTV_le_of_straddling_threshold
    (p q : Fin n → ℝ) (hp : ValidParameters p) (hq : ValidParameters q)
    (hn : 0 < n) {k : ℕ} (hk : k < n)
    (hqmean : (∑ i, q i) ≤ (k : ℝ))
    (hpmean : ((k + 1 : ℕ) : ℝ) ≤ ∑ i, p i)
    (hactive : homogenizedProductTV p q =
      tailDiff (fun _ : Fin n ↦ parameterMean p)
        (fun _ ↦ parameterMean q) (k + 1)) :
    homogenizedProductTV p q ≤ productTV p q := by
  have hqtail := pbTail_le_constMean_of_mean_le_threshold q hq hn hk hqmean
  have hptail := constMean_pbTail_le_of_threshold_le_mean p hp hn hk hpmean
  have htest := tailDiff_le_productTV p q (k + 1)
  rw [hactive]
  unfold tailDiff at htest ⊢
  linarith

/-- The `8/9` bound is strict in the straddling-means case whenever the
homogenized distance is positive. -/
theorem eightNinths_lt_productTV_of_straddling_threshold
    (p q : Fin n → ℝ) (hp : ValidParameters p) (hq : ValidParameters q)
    (hn : 0 < n) {k : ℕ} (hk : k < n)
    (hqmean : (∑ i, q i) ≤ (k : ℝ))
    (hpmean : ((k + 1 : ℕ) : ℝ) ≤ ∑ i, p i)
    (hactive : homogenizedProductTV p q =
      tailDiff (fun _ : Fin n ↦ parameterMean p)
        (fun _ ↦ parameterMean q) (k + 1))
    (hpos : 0 < homogenizedProductTV p q) :
    (8 / 9 : ℝ) * homogenizedProductTV p q < productTV p q := by
  have h := homogenizedProductTV_le_of_straddling_threshold p q hp hq hn hk
    hqmean hpmean hactive
  nlinarith

end
end PoissonBinomialComparison
