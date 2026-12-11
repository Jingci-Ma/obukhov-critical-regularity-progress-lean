import Obukhov.PhysicalSaturation
import Obukhov.ExposureClockFromFourthPower

open Set MeasureTheory
noncomputable section
namespace Obukhov

/-- A physical single-shell occupation budget yields a duration cost for
negative exposure on every proper window, without any sign restriction
on the intervening shells. -/
theorem physical_exposure_time_fourth {μ T a b : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    ((∫ t in a..b, negPart (Z t) (k+3))*r^(k+3))^4 ≤
      (b-a)^3*(M^3*(5+r)/r)*r^(k+3) := by
  intro r M
  let f : ℝ → ℝ := fun t => (r^(k+3)*negPart (Z t) (k+3))^4
  have hf0 (t : ℝ) : 0 ≤ f t := by dsimp [f]; positivity
  have hcont : ContinuousOn Z (Icc 0 b) := fun t ht => ((hZ t ⟨ht.1,ht.2.trans_lt hb⟩).mono
    (fun _ hu => ⟨hu.1,hu.2.trans_lt hb⟩)).continuousWithinAt
  have hneg : ContinuousOn (fun t => negPart (Z t) (k+3)) (Icc 0 b) := by
    unfold negPart
    have hp : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact hp.comp_continuousOn (((coord (k+3)).continuous.comp_continuousOn hcont).neg.prodMk continuousOn_const)
  have hf : ContinuousOn f (Icc 0 b) := (continuousOn_const.mul hneg).pow 4
  have hdiv : (∫ t in a..b, f t) ≤ ∫ t in 0..b, f t := by
    have h01 : IntervalIntegrable f volume 0 a := (hf.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc ha
    have h12 : IntervalIntegrable f volume a b := (hf.mono (Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc hab
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume) h01 h12
    have hnon := intervalIntegral.integral_nonneg (μ := volume) ha (fun t _ => hf0 t)
    linarith only [hsum,hnon]
  have hOcc := physical_negative_l4_occupation hμ0.le hμ1 hZ ⟨ha.trans hab,hb⟩ k
  change r*(∫ t in 0..b, f t) ≤ r^(k+3)*M^3*(5+r) at hOcc
  have hr : 0 < r := Real.sqrt_pos.mpr hμ0
  have hcap : (∫ t in a..b, f t) ≤ (M^3*(5+r)/r)*r^(k+3) := by
    have hh : (∫ t in 0..b, f t) ≤ (r^(k+3)*M^3*(5+r))/r := by
      apply (le_div_iff₀ hr).2
      rw [mul_comm]
      exact hOcc
    exact hdiv.trans (hh.trans_eq (by ring))
  exact negExposure_clock_of_fourth_budget hZ ha hab hb (k+3) hcap

end Obukhov
