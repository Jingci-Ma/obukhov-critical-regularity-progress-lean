import Obukhov.Exposure
import Obukhov.TwoSidedAgeObstruction

open Set MeasureTheory
open scoped Interval
namespace Obukhov

/-- The smooth primitive of `1/(|x|+ε)`, normalized to vanish at zero. -/
noncomputable def upstreamLogPrimitive (ε x : ℝ) : ℝ :=
  ∫ u in 0..x, (|u| + ε)⁻¹

private theorem tollIntegrand_cont {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun u : ℝ => (|u| + ε)⁻¹) :=
  (continuous_abs.add continuous_const).inv₀
    (fun _ => (add_pos_of_nonneg_of_pos (abs_nonneg _) hε).ne')

theorem upstreamLogPrimitive_hasDerivAt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (upstreamLogPrimitive ε) ((|x| + ε)⁻¹) x := by
  have hc := tollIntegrand_cont hε
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem upstreamLogPrimitive_of_nonneg {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    upstreamLogPrimitive ε x = Real.log (1 + x / ε) := by
  have hder (u : ℝ) (hu : u ∈ Ioo 0 x) :
      HasDerivAt (fun t : ℝ => Real.log (t + ε)) ((|u| + ε)⁻¹) u := by
    have h := ((hasDerivAt_id u).add_const ε).log (by change u + ε ≠ 0; linarith [hu.1])
    simpa [abs_of_nonneg hu.1.le, one_div] using h
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (ContinuousOn.log (continuous_id.add continuous_const).continuousOn
      (fun u (hu : u ∈ Icc 0 x) => (add_pos_of_nonneg_of_pos hu.1 hε).ne'))
    hder ((tollIntegrand_cont hε).intervalIntegrable 0 x)
  unfold upstreamLogPrimitive
  rw [hh]
  simp only [id_eq, zero_add]
  rw [← Real.log_div (by linarith : x + ε ≠ 0) hε.ne']
  congr 1
  field_simp
  ring

private theorem upstreamLogPrimitive_of_nonpos {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 0) :
    upstreamLogPrimitive ε x = - Real.log (1 + (-x) / ε) := by
  have hder (u : ℝ) (hu : u ∈ Ioo x 0) :
      HasDerivAt (fun t : ℝ => -Real.log (-t + ε)) ((|u| + ε)⁻¹) u := by
    have h := (((hasDerivAt_id u).neg.add_const ε).log (by change -u + ε ≠ 0; linarith [hu.2])).neg
    simpa only [id_eq, Pi.neg_apply, neg_div, neg_neg, one_div, abs_of_nonpos hu.2.le] using h
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (ContinuousOn.log (continuous_id.neg.add continuous_const).continuousOn
      (fun u (hu : u ∈ Icc x 0) => (add_pos_of_nonneg_of_pos (neg_nonneg.mpr hu.2) hε).ne')).neg
    hder ((tollIntegrand_cont hε).intervalIntegrable x 0)
  unfold upstreamLogPrimitive
  rw [intervalIntegral.integral_symm x 0, hh]
  simp only [id_eq, neg_zero, zero_add, sub_neg_eq_add]
  rw [show -( -Real.log ε + Real.log (-x + ε)) = -(Real.log (-x + ε) - Real.log ε) by ring]
  have hl := Real.log_div (by linarith : -x + ε ≠ 0) hε.ne'
  rw [← hl]
  congr 2
  field_simp
  ring

private theorem upstreamLogPrimitive_upper {ε x : ℝ} (hε : 0 < ε) :
    upstreamLogPrimitive ε x ≤ Real.log (1 + max x 0 / ε) := by
  rcases le_total 0 x with hx | hx
  · rw [upstreamLogPrimitive_of_nonneg hε hx, max_eq_left hx]
  · rw [upstreamLogPrimitive_of_nonpos hε hx, max_eq_right hx, zero_div, add_zero, Real.log_one]
    exact neg_nonpos.mpr (Real.log_nonneg (by linarith [div_nonneg (neg_nonneg.mpr hx) hε.le]))

private theorem upstreamLogPrimitive_lower {ε x : ℝ} (hε : 0 < ε) :
    -Real.log (1 + max (-x) 0 / ε) ≤ upstreamLogPrimitive ε x := by
  rcases le_total 0 x with hx | hx
  · rw [upstreamLogPrimitive_of_nonneg hε hx, max_eq_right (neg_nonpos.mpr hx), zero_div,
      add_zero, Real.log_one, neg_zero]
    apply Real.log_nonneg
    linarith [div_nonneg hx hε.le]
  · rw [upstreamLogPrimitive_of_nonpos hε hx, max_eq_left (neg_nonneg.mpr hx)]

theorem abs_upstreamLogPrimitive {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |upstreamLogPrimitive ε x| = Real.log (1 + |x| / ε) := by
  rcases le_total 0 x with h | h
  · rw [upstreamLogPrimitive_of_nonneg hε h, abs_of_nonneg h, abs_of_nonneg]
    exact Real.log_nonneg (by linarith [div_nonneg h hε.le])
  · rw [upstreamLogPrimitive_of_nonpos hε h, abs_neg, abs_of_nonpos h, abs_of_nonneg]
    exact Real.log_nonneg (by linarith [div_nonneg (neg_nonneg.mpr h) hε.le])

/-- Scalar upstream logarithmic toll, with no sign-change assumptions. -/
theorem upstream_log_toll {a b μ ε : ℝ} {v c y : ℝ → ℝ}
    (hab : a ≤ b) (hε : 0 < ε)
    (hv : ContinuousOn v (Icc a b)) (hc : ContinuousOn c (Icc a b))
    (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt v (μ * y t ^ 2 - c t * v t) t) :
    μ * (∫ t in a..b, y t ^ 2 / (|v t| + ε)) ≤
      Real.log (1 + max (-v a) 0 / ε) + Real.log (1 + max (v b) 0 / ε) +
        ∫ t in a..b, |c t| := by
  have hJ : ContinuousOn (fun t => (|v t| + ε)⁻¹) (Icc a b) :=
    (tollIntegrand_cont hε).comp_continuousOn hv
  have hD := hJ.mul (((continuousOn_const (c := μ)).mul (hy.pow 2)).sub (hc.mul hv))
  have hB := hc.abs
  have hE := (hy.pow 2).mul hJ
  have hC : Continuous (upstreamLogPrimitive ε) := continuous_iff_continuousAt.2
    (fun t => (upstreamLogPrimitive_hasDerivAt hε t).continuousAt)
  have hbal := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hC.comp_continuousOn hv)
    (fun t ht => (upstreamLogPrimitive_hasDerivAt hε (v t)).comp t (hd t ht))
    (hD.intervalIntegrable_of_Icc hab)
  have hpoint (t : ℝ) :
      μ * (y t ^ 2 * (|v t| + ε)⁻¹) ≤
      (|v t| + ε)⁻¹ * (μ * y t ^ 2 - c t * v t) + |c t| := by
    have hpos : 0 < |v t| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    have hcv : c t * v t ≤ |c t| * (|v t| + ε) := calc
      c t * v t ≤ |c t * v t| := le_abs_self _
      _ = |c t| * |v t| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (abs_nonneg _)
    have hdv := (div_le_iff₀ hpos).2 hcv
    rw [div_eq_mul_inv] at hdv
    linarith only [hdv]
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab
    (((continuousOn_const (c := μ)).mul hE).intervalIntegrable_of_Icc hab)
    ((hD.add hB).intervalIntegrable_of_Icc hab) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hD.intervalIntegrable_of_Icc hab) (hB.intervalIntegrable_of_Icc hab),
    hbal] at hm
  have hends : upstreamLogPrimitive ε (v b) - upstreamLogPrimitive ε (v a) ≤
      Real.log (1 + max (-v a) 0 / ε) + Real.log (1 + max (v b) 0 / ε) := by
    linarith only [upstreamLogPrimitive_lower hε (x := v a), upstreamLogPrimitive_upper hε (x := v b)]
  exact (by simpa only [div_eq_mul_inv, Function.comp_apply] using hm :
    μ * (∫ t in a..b, y t ^ 2 / (|v t| + ε)) ≤
      upstreamLogPrimitive ε (v b) - upstreamLogPrimitive ε (v a) + ∫ t in a..b, |c t|).trans
      (add_le_add_right hends _)

/-- Exact log-weighted upstream toll for a proper Obukhov interval,
with no assumptions on the signs of the three shells. -/
theorem obukhov_upstream_log_toll {μ T a b ε : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hε : 0 < ε) (k : ℕ) :
    μ * (∫ t in a..b, (Z t (k+2))^2 / (|Z t (k+1)| + ε)) ≤
      Real.log (1 + negPart (Z a) (k+1) / ε) +
        Real.log (1 + shellPos (Z b) (k+1) / ε) + ∫ t in a..b, |Z t k| := by
  have hD (t : ℝ) (ht : t ∈ Icc a b) :=
    (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)
  have hc : ContinuousOn Z (Icc a b) := fun t ht => (hD t ht).continuousWithinAt
  have hz (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc a b) :=
    (coord j).continuous.comp_continuousOn hc
  exact upstream_log_toll hab hε (hz (k+1)) (hz k) (hz (k+2)) (fun t ht => by
    have he := ((hasDerivWithinAt_coord (hD t (Ioo_subset_Icc_self ht)) (k+1)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    simpa only [F_apply,prev_succ] using he)

end Obukhov
