import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
open scoped Real Interval
noncomputable section
namespace Obukhov.Astra

/-- Scalar angle for a moving or frozen upper normalization. -/
def phase (μ : ℝ) (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.arctan (√μ * √(F t) / √(G t - μ * F t))

private theorem algebra {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (d g : ℝ) :
    1 / (1 + (s*p/q)^2) *
      ((s*(d/(2*p))*q - s*p*((g-s^2*d)/(2*q))) / q^2) =
      s * (d - p^2*g/(q^2+s^2*p^2)) / (2*p*q) := by
  field_simp
  ring

theorem phase_derivative {μ t d g : ℝ} {F G : ℝ → ℝ} (hμ : 0 < μ)
    (hp : 0 < F t) (hq : μ*F t < G t)
    (hf : HasDerivAt F d t) (hg : HasDerivAt G g t) :
    HasDerivAt (phase μ F G)
      (√μ * (d - F t*g/G t) / (2*√(F t)*√(G t-μ*F t))) t := by
  have hd := (((hf.sqrt hp.ne').const_mul (√μ)).div
    ((hg.sub (hf.const_mul μ)).sqrt (sub_pos.mpr hq).ne')
    (Real.sqrt_pos_of_pos (sub_pos.mpr hq)).ne').arctan
  have he := algebra (Real.sqrt_pos_of_pos hp) (Real.sqrt_pos_of_pos (sub_pos.mpr hq))
    (Real.sqrt_pos_of_pos hμ) d g
  rw [Real.sq_sqrt hμ.le, Real.sq_sqrt hp.le, Real.sq_sqrt (sub_pos.mpr hq).le,
    sub_add_cancel] at he
  rw [← he]
  simpa only [phase, Pi.div_apply, Pi.sub_apply, Real.sq_sqrt (sub_pos.mpr hq).le] using hd

theorem phase_rate {μ f g y u d C : ℝ} (hμ : 0 < μ) (hf : 0 < f)
    (hg : μ*f < g) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hs : g ≤ y^2+μ*f) (hC : 0 ≤ C) (hF : f ≤ u^2+C^2)
    (hd : d ≤ 0) :
    u - C ≤ (√μ * (2*y*u^2 - f*d/g) / (2*√f*√(g-μ*f))) / √μ := by
  have hp := Real.sqrt_pos_of_pos hf
  have hq := Real.sqrt_pos_of_pos (sub_pos.mpr hg)
  have hg' := (mul_pos hμ hf).trans hg
  have hn := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf.le hd) hg'.le
  have hqp : √(g-μ*f) ≤ y := (Real.sqrt_le_left hy).2 (by linarith)
  have hx : √f ≤ u+C := (Real.sqrt_le_left (by positivity)).2 (by
    nlinarith only [hF, mul_nonneg hu hC])
  have hu' : (u-C)*√f ≤ u^2 := by
    rcases le_total C u with h | h
    · nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h), sq_nonneg C]
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le).trans (sq_nonneg _)
  rw [div_right_comm, mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos hμ).ne']
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hn, mul_le_mul_of_nonneg_right hu' hq.le,
    mul_le_mul_of_nonneg_right hqp (sq_nonneg u)]

/-- A bound on the entire exposure, with no hypothesis on the size of y. -/
theorem phase_exposure {μ a b C : ℝ} {F G u y g : ℝ → ℝ} (hμ : 0 < μ)
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hfc : ContinuousOn F (Icc a b)) (hgc : ContinuousOn G (Icc a b))
    (huc : ContinuousOn u (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < F t)
    (hq : ∀ t ∈ Icc a b, μ * F t < G t)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt F (2*y t*(u t)^2) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt G (g t) t)
    (hd : ∀ t ∈ Ioo a b, g t ≤ 0)
    (hy : ∀ t ∈ Ioo a b, 0 ≤ y t)
    (hu : ∀ t ∈ Ioo a b, 0 ≤ u t)
    (hs : ∀ t ∈ Ioo a b, G t ≤ (y t)^2+μ*F t)
    (hF : ∀ t ∈ Ioo a b, F t ≤ (u t)^2+C^2) :
    (∫ t in a..b, u t) ≤ π / (2*√μ) + (b-a)*C := by
  have hr := Real.sqrt_pos_of_pos hμ
  let P := fun t => phase μ F G t / √μ
  let D := fun t => (√μ * (2*y t*(u t)^2 - F t*g t/G t) /
    (2*√(F t)*√(G t-μ*F t))) / √μ
  have hc : ContinuousOn P (Icc a b) := by
    have ht := ((continuousOn_const (c := √μ)).mul hfc.sqrt).div
      (hgc.sub (continuousOn_const.mul hfc)).sqrt
      (fun t h => (Real.sqrt_pos_of_pos (sub_pos.mpr (hq t h))).ne')
    exact (Real.continuous_arctan.comp_continuousOn ht).div_const _
  have hder (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivWithinAt P (D t) (Ioi t) t :=
    ((phase_derivative hμ (hp t (Ioo_subset_Icc_self ht)) (hq t (Ioo_subset_Icc_self ht))
      (hf t ht) (hg t ht)).div_const _).hasDerivWithinAt
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab hc hder
    ((huc.sub (continuousOn_const (c := C))).integrableOn_Icc (μ := volume))
    (fun t ht => phase_rate hμ (hp t (Ioo_subset_Icc_self ht)) (hq t (Ioo_subset_Icc_self ht))
      (hy t ht) (hu t ht) (hs t ht) hC (hF t ht) (hd t ht))
  rw [intervalIntegral.integral_sub (huc.intervalIntegrable_of_Icc hab)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul] at h
  have hpa : 0 ≤ P a := div_nonneg (Real.arctan_nonneg.mpr (by positivity)) hr.le
  have hpb : P b ≤ π/(2*√μ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right
      (Real.arctan_lt_pi_div_two _).le hr.le
  linarith only [h,hpa,hpb]

end Obukhov.Astra
