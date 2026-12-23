import PoissonBinomialComparison.Homogenization
import PoissonBinomialComparison.HomogenizationBridge

/-!
# Reduction from ordered to unrestricted homogenization bounds

An ordered-pair estimate at fixed means implies the corresponding unrestricted
estimate. Positive mean gaps use the ordered reduction; negative gaps are
handled by exchanging the two laws, and zero gaps have identical homogenized
laws.
-/

namespace PoissonBinomialComparison

open scoped BigOperators

noncomputable section

/-- Product total variation is symmetric in its two parameter vectors. -/
theorem productTV_comm {n : ℕ} (p q : Fin n → ℝ) :
    productTV p q = productTV q p := by
  unfold productTV
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  rw [abs_sub_comm]

/-- Homogenized product total variation is symmetric in the two vectors. -/
theorem homogenizedProductTV_comm {n : ℕ} (p q : Fin n → ℝ) :
    homogenizedProductTV p q = homogenizedProductTV q p := by
  unfold homogenizedProductTV
  exact productTV_comm _ _

/-- If the `8/9` inequality holds for every coordinatewise ordered pair, it
holds for every pair of valid parameter vectors. -/
theorem eightNinthsHomogenizationBound_of_ordered {n : ℕ}
    (hordered : ∀ p q : Fin n → ℝ,
      ValidParameters p → ValidParameters q →
      (∀ i, q i ≤ p i) →
      (8 / 9 : ℝ) * homogenizedProductTV p q ≤ productTV p q) :
    EightNinthsHomogenizationBound n := by
  intro p q hp hq
  rcases lt_trichotomy (meanGap p q) 0 with hneg | hzero | hpos
  · have hgap : 0 < ∑ i, (q i - p i) := by
      simpa [meanGap] using (neg_pos.mpr hneg)
    obtain ⟨q', hpq', hq'valid, hsum, htv⟩ :=
      exists_ordered_productTV_reduction q p hq hp hgap
    have hmean : parameterMean q' = parameterMean q := by
      unfold parameterMean
      rw [hsum]
    have hhom : homogenizedProductTV q' p = homogenizedProductTV q p := by
      unfold homogenizedProductTV
      rw [hmean]
    have horderedBound := hordered q' p hq'valid hp hpq'
    rw [hhom] at horderedBound
    have htv' : productTV q' p ≤ productTV p q := by
      calc
        productTV q' p ≤ productTV q p := htv
        _ = productTV p q := productTV_comm q p
    calc
      (8 / 9 : ℝ) * homogenizedProductTV p q =
          (8 / 9 : ℝ) * homogenizedProductTV q p := by
            rw [homogenizedProductTV_comm]
      _ ≤ productTV q' p := horderedBound
      _ ≤ productTV p q := htv'
  · exact eightNinthsHomogenizationBound_of_meanGap_eq_zero p q hzero
  · have hgap : 0 < ∑ i, (p i - q i) := by
      simpa [meanGap] using hpos
    obtain ⟨p', hqp', hp'valid, hsum, htv⟩ :=
      exists_ordered_productTV_reduction p q hp hq hgap
    have hmean : parameterMean p' = parameterMean p := by
      unfold parameterMean
      rw [hsum]
    have hhom : homogenizedProductTV p' q = homogenizedProductTV p q := by
      unfold homogenizedProductTV
      rw [hmean]
    have horderedBound := hordered p' q hp'valid hq hqp'
    rw [hhom] at horderedBound
    exact horderedBound.trans htv

end

end PoissonBinomialComparison
