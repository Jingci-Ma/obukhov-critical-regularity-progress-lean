import Obukhov.ExposureSummability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar bounds for faster-than-inverse-time blow-up. -/

open Set
open scoped BigOperators

noncomputable section

namespace Obukhov

/-- The exact log clock on a proper interval below the terminal time. -/
theorem integral_inv_remaining {a b T C : ℝ} (hab : a ≤ b) (hb : b < T) :
    (∫ t in a..b, C/(T-t)) = C * (Real.log (T-a) - Real.log (T-b)) := by
  have hc : ContinuousOn (fun t : ℝ => C/(T-t)) (uIcc a b) := by
    apply continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (sub_pos.mpr (ht.2.trans_lt hb)).ne'
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => -(C*Real.log (T-s))) (C/(T-t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hne : T-t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hb)).ne'
    have hsub := (hasDerivAt_const t T).sub (hasDerivAt_id t)
    have h := ((Real.hasDerivAt_log hne).comp t hsub).const_mul C |>.neg
    convert h using 1
    simp [div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- A logarithmic upper bound on a proper Type I window. -/
theorem negExposure_window_le_log_clock {μ T a b C : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (k : ℕ) (hbnd : ∀ t ∈ Icc a b, (T-t) * negPart (Z t) k ≤ C) :
    negExposure Z k b - negExposure Z k a ≤
      C * (Real.log (T-a) - Real.log (T-b)) := by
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
  have hg : ContinuousOn (fun t : ℝ => C/(T-t)) (Icc a b) := by
    apply continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
    intro t ht
    exact (sub_pos.mpr (ht.2.trans_lt hb)).ne'
  have hm := intervalIntegral.integral_mono_on hab hab' (hg.intervalIntegrable_of_Icc hab)
    (fun t ht => (le_div_iff₀ (sub_pos.mpr (ht.2.trans_lt hb))).mpr (by
      simpa only [mul_comm] using hbnd t ht))
  rw [integral_inv_remaining hab hb] at hm
  have hs := intervalIntegral.integral_add_adjacent_intervals h0a hab'
  change (∫ t in (0:ℝ)..b, f t) - (∫ t in (0:ℝ)..a, f t) ≤ _
  linarith

/-- Positive square-summable seeds pay an aggregate n-log-n cost. -/
theorem sum_log_inv_ge_of_sum_sq_le {n : ℕ} {S : ℝ} (hn : 0 < n) (hS : 0 < S)
    (a : ℕ → ℝ) (ha : ∀ k ∈ Finset.range n, 0 < a k)
    (hs : ∑ k ∈ Finset.range n, (a k)^2 ≤ S) :
    ((n:ℝ)/2) * Real.log ((n:ℝ)/S) ≤ ∑ k ∈ Finset.range n, Real.log (1/a k) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let D := (n:ℝ)/S
  have hD : 0 < D := div_pos hn' hS
  have hpt : ∀ k ∈ Finset.range n,
      Real.log D - 2*Real.log (1/a k) ≤ D*(a k)^2-1 := by
    intro k hk
    have h := Real.log_le_sub_one_of_pos (mul_pos hD (pow_pos (ha k hk) 2))
    rw [Real.log_mul hD.ne' (pow_ne_zero _ (ha k hk).ne'), Real.log_pow] at h
    rw [one_div, Real.log_inv]
    norm_num at h
    linarith
  have h := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hd : D * S = n := by dsimp [D]; field_simp [hS.ne']
  have hp := mul_le_mul_of_nonneg_left hs hD.le
  nlinarith

end Obukhov
