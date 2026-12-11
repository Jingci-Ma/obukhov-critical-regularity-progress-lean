import Obukhov.FrozenAheadFlux

open Set MeasureTheory
noncomputable section
namespace Obukhov

/-- The finite-interval Hölder bound with exponent four, proved by the
tangent inequality for the fourth power. -/
theorem exposure_integral_fourth_le {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (∫ t in a..b, f t)^4 ≤ (b-a)^3*(∫ t in a..b, (f t)^4) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  let J : ℝ := ∫ t in a..b, f t
  let K : ℝ := ∫ t in a..b, (f t)^4
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab'
  let c := J/L
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab h0
  have hc0 : 0 ≤ c := div_nonneg hJ0 hL.le
  have hpt (t : ℝ) (ht : t ∈ Icc a b) : (4*c^3)*f t ≤ (f t)^4+3*c^4 := by
    have hf0 := h0 t ht
    have hn : 0 ≤ (f t)^2+2*c*f t+3*c^2 := by positivity
    nlinarith only [mul_nonneg (sq_nonneg (f t-c)) hn]
  have hI : IntervalIntegrable f volume a b := hc.intervalIntegrable_of_Icc hab
  have hpowI : IntervalIntegrable (fun t => (f t)^4) volume a b := (hc.pow 4).intervalIntegrable_of_Icc hab
  have hkI : IntervalIntegrable (fun _ : ℝ => 3*c^4) volume a b := continuous_const.intervalIntegrable a b
  have hh := intervalIntegral.integral_mono_on hab (hI.const_mul (4*c^3)) (hpowI.add hkI) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hpowI hkI,
    intervalIntegral.integral_const, smul_eq_mul] at hh
  change (4*c^3)*J ≤ K+L*(3*c^4) at hh
  have hJ : J = L*c := by dsimp [c]; field_simp [hL.ne']
  change J^4 ≤ L^3*K
  rw [hJ] at hh ⊢
  have hmid : L*c^4 ≤ K := by linarith only [hh]
  rw [mul_pow,pow_succ L 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left hmid (pow_nonneg hL.le _)

/-- Translate a physical fourth-power occupation budget into a lower bound
on the duration required to generate a given unweighted exposure. -/
theorem negExposure_clock_of_fourth_budget {μ T a b C : ℝ}
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ)
    (hCap : (∫ t in a..b, ((Real.sqrt μ)^k*negPart (Z t) k)^4) ≤ C*(Real.sqrt μ)^k) :
    ((∫ t in a..b, negPart (Z t) k) * (Real.sqrt μ)^k)^4 ≤
      (b-a)^3*C*(Real.sqrt μ)^k := by
  have hcont : ContinuousOn Z (Icc a b) := fun t ht => ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
    (fun _ hu => ⟨ha.trans hu.1,hu.2.trans_lt hb⟩)).continuousWithinAt
  have hneg : ContinuousOn (fun t => negPart (Z t) k) (Icc a b) := by
    unfold negPart
    have hp : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact hp.comp_continuousOn (((coord k).continuous.comp_continuousOn hcont).neg.prodMk continuousOn_const)
  have hh := exposure_integral_fourth_le hab (f := fun t => (Real.sqrt μ)^k*negPart (Z t) k) (continuousOn_const.mul hneg)
    (fun _ _ => mul_nonneg (pow_nonneg (Real.sqrt_nonneg μ) _) (le_max_right _ _))
  rw [intervalIntegral.integral_const_mul, mul_comm ((Real.sqrt μ)^k)] at hh
  have hl : 0 ≤ (b-a)^3 := pow_nonneg (sub_nonneg.mpr hab) 3
  exact hh.trans ((mul_le_mul_of_nonneg_left hCap hl).trans_eq (by ring))

end Obukhov
