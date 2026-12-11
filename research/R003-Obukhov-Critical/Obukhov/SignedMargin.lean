import Obukhov.Exposure

open Set MeasureTheory
open scoped Interval
namespace Obukhov

private lemma positivePart_suffix_le {a b t : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (ht : t ∈ Icc a b) :
    (∫ s in t..b, max (f s) 0) ≤ ∫ s in a..b, max (f s) 0 := by
  have hc : Continuous (fun s => max (f s) 0) := hf.max continuous_const
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable a t) (hc.intervalIntegrable t b)
  have hnon := intervalIntegral.integral_nonneg (μ := volume) ht.1
    (f := fun s => max (f s) 0) (fun _ _ => le_max_right _ _)
  linarith

/-- A lower bound on the Duhamel kernel and an upper bound on its initial
factor are controlled by opposite signed parts of the scalar coefficient. -/
private theorem signed_margin_integral_global_coeff {a b μ Kp Kn : ℝ} {y c v : ℝ → ℝ}
    (hab : a ≤ b) (hμ : 0 ≤ μ) (hc : Continuous c)
    (hv : ContinuousOn v (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt y (μ * v t ^ 2 - c t * y t) t)
    (hp : (∫ t in a..b, max (c t) 0) ≤ Kp)
    (hn : (∫ t in a..b, max (-c t) 0) ≤ Kn) :
    μ * (∫ t in a..b, v t ^ 2) ≤
      Real.exp Kp * (max (y b) 0 + Real.exp Kn * max (-y a) 0) := by
  let A := fun t => ∫ u in b..t, c u
  have hA (t : ℝ) : HasDerivAt A (c t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable b t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt
  have hAc' : Continuous (fun t => Real.exp (A t)) := Real.continuous_exp.comp hAc
  have hAb : A b = 0 := intervalIntegral.integral_same
  have hA_lower (t : ℝ) (ht : t ∈ Icc a b) : -Kp ≤ A t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht.2 (hc.intervalIntegrable t b)
      ((hc.max (continuous_const (y := (0:ℝ)))).intervalIntegrable t b)
      (fun _ _ => le_max_left _ _)
    dsimp [A]
    rw [intervalIntegral.integral_symm t b]
    linarith [positivePart_suffix_le hc ht, hp]
  have hA_upper : A a ≤ Kn := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab (hc.neg.intervalIntegrable a b)
      ((hc.neg.max (continuous_const (y := (0:ℝ)))).intervalIntegrable a b)
      (fun _ _ => le_max_left _ _)
    dsimp [A]
    rw [intervalIntegral.integral_symm a b, ← intervalIntegral.integral_neg]
    exact h.trans hn
  have hInt : ContinuousOn (fun t => Real.exp (A t) * (μ * v t ^ 2)) (Icc a b) :=
    hAc'.continuousOn.mul (continuousOn_const.mul (hv.pow 2))
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => Real.exp (A t) * y t) (Real.exp (A t) * (μ * v t ^ 2)) t := by
    convert ((hA t).exp.mul (hd t ht)) using 1; ring
  have hbal := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hAc'.continuousOn.mul hy) hderiv (hInt.intervalIntegrable_of_Icc hab)
  rw [hAb, Real.exp_zero, one_mul] at hbal
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuousOn_const.mul (continuousOn_const.mul (hv.pow 2))).intervalIntegrable_of_Icc hab)
    (hInt.intervalIntegrable_of_Icc hab)
    (fun t ht => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hA_lower t ht))
      (mul_nonneg hμ (sq_nonneg _)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hbal] at hmono
  have hterm : -(Real.exp (A a) * y a) ≤ Real.exp Kn * max (-y a) 0 := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hA_upper) (le_max_right _ _))
  calc
    μ * (∫ t in a..b, v t ^ 2) =
        Real.exp Kp * (Real.exp (-Kp) * (μ * (∫ t in a..b, v t ^ 2))) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hmono.trans (by linarith [le_max_left (y b) (0:ℝ)])) (Real.exp_pos _).le

/-- Backward Duhamel bound from the signed coefficient budgets and endpoint signs.
Continuity is required only on the window. -/
theorem signed_margin_integral {a b μ Kp Kn : ℝ} {y c v : ℝ → ℝ}
    (hab : a ≤ b) (hμ : 0 ≤ μ) (hc : ContinuousOn c (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt y (μ * v t ^ 2 - c t * y t) t)
    (hp : (∫ t in a..b, max (c t) 0) ≤ Kp)
    (hn : (∫ t in a..b, max (-c t) 0) ≤ Kn) :
    μ * (∫ t in a..b, v t ^ 2) ≤
      Real.exp Kp * (max (y b) 0 + Real.exp Kn * max (-y a) 0) := by
  let q := fun t : ℝ => min b (max a t)
  have hq : Continuous q := continuous_const.min (continuous_const.max continuous_id)
  have hqm : MapsTo q univ (Icc a b) := fun t _ =>
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  let d := c ∘ q
  have hdc : Continuous d := continuousOn_univ.1 (hc.comp hq.continuousOn hqm)
  have hd_eq (t : ℝ) (ht : t ∈ Icc a b) : d t = c t := by
    simp [d, q, max_eq_right ht.1, min_eq_right ht.2]
  apply signed_margin_integral_global_coeff hab hμ hdc hv hy
  · intro t ht
    rw [hd_eq t ⟨ht.1.le, ht.2.le⟩]
    exact hd t ht
  · convert hp using 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    simp only [hd_eq t ht]
  · convert hn using 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    simp only [hd_eq t ht]

end Obukhov
