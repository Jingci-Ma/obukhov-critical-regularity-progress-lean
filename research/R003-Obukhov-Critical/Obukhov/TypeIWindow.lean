import Obukhov.ExposureSummability

/-! A proper-time integral bound for inverse-remaining-time growth. -/

open Set

noncomputable section

namespace Obukhov

/-- A pointwise Type I assumption bounds the predecessor exposure over a
proper window by the time length divided by the final time remainder. -/
theorem typeI_negExposure_window_le_ratio {μ T a b C : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k : ℕ, (T-t) * negPart (Z t) k ≤ C)
    (k : ℕ) :
    negExposure Z k b - negExposure Z k a ≤ (C/(T-b))*(b-a) := by
  let f : ℝ → ℝ := fun t => negPart (Z t) k
  have hZc : ContinuousOn Z (Icc 0 b) := fun t ht =>
    ((hZ t ⟨ht.1, ht.2.trans_lt hb⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt hb⟩)).continuousWithinAt
  have hf : ContinuousOn f (Icc 0 b) := by
    have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact hmax.comp_continuousOn
      (((coord k).continuous.comp_continuousOn hZc).neg.prodMk continuousOn_const)
  have h0a : IntervalIntegrable f MeasureTheory.volume 0 a :=
    (hf.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc ha
  have hab' : IntervalIntegrable f MeasureTheory.volume a b :=
    (hf.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
  have hpoint : ∀ t ∈ Icc a b, f t ≤ C/(T-b) := by
    intro t ht
    apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
    rw [mul_comm]
    have hcompare : (T-b) * f t ≤ (T-t) * f t :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 T) (le_max_right _ _)
    exact hcompare.trans (hbound t ⟨ha.trans ht.1, ht.2.trans_lt hb⟩ k)
  have hm := intervalIntegral.integral_mono_on hab hab'
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b :
      IntervalIntegrable (fun _ : ℝ => C/(T-b)) MeasureTheory.volume a b)
    hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
  have hs := intervalIntegral.integral_add_adjacent_intervals h0a hab'
  change (∫ t in (0:ℝ)..b, f t) - (∫ t in (0:ℝ)..a, f t) ≤ _
  linarith

end Obukhov
