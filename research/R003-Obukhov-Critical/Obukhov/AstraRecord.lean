import Obukhov.AstraAngle

open Set MeasureTheory
open scoped Real Interval
noncomputable section
namespace Obukhov.Astra

theorem anti {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Ioo a b, f' t ≤ 0) : AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b) hc
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).hasDerivWithinAt
  · rwa [interior_Icc]

theorem mono {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b) hc
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).hasDerivWithinAt
  · rwa [interior_Icc]

def block (μ : ℝ) (z w a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  (z t)^2 + μ*(w t)^2 + μ^2*(a t)^2 + μ^3*(b t)^2

/-- Four consecutive shells, with the first two coordinates negated. -/
theorem block_derivative {μ t l v : ℝ} {z w a b : ℝ → ℝ}
    (hz : HasDerivAt z (l*z t + μ*(w t)^2) t)
    (hw : HasDerivAt w (μ*(a t)^2-z t*w t) t)
    (ha : HasDerivAt a (-w t*a t-μ*(b t)^2) t)
    (hb : HasDerivAt b (a t*b t-μ*v^2) t) :
    HasDerivAt (block μ z w a b) (2*l*(z t)^2-2*μ^4*b t*v^2) t := by
  convert (((hz.pow 2).add ((hw.pow 2).const_mul μ)).add
    ((ha.pow 2).const_mul (μ^2))).add ((hb.pow 2).const_mul (μ^3)) using 1
  ring

theorem block_cap {μ M z w a b : ℝ} (hμ : 0 < μ) (hm : μ ≤ 1) (hM : 0 < M)
    (h : z^2 + μ*w^2 + μ^2*a^2 + μ^3*b^2 ≤ 4*M^2) :
    z ≤ (2/√μ)*M ∧ w ≤ (2/√μ)*M := by
  have hc : ((2/√μ)*M)^2 * μ = 4*M^2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hμ.le]
    field_simp
    ring
  have ha : 0 ≤ μ^2*a^2 := by positivity
  have hb : 0 ≤ μ^3*b^2 := by positivity
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    apply le_of_mul_le_mul_right _ hμ
    nlinarith only [hc, h, ha, hb, mul_nonneg hμ.le (sq_nonneg w),
      mul_le_mul_of_nonneg_left hm (sq_nonneg z)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    apply le_of_mul_le_mul_right _ hμ
    nlinarith only [hc, h, ha, hb, sq_nonneg z]

theorem pair_derivative {μ t v : ℝ} {a b w : ℝ → ℝ}
    (ha : HasDerivAt a (-w t*a t-μ*(b t)^2) t)
    (hb : HasDerivAt b (a t*b t-μ*v^2) t) :
    HasDerivAt (fun u => (a u)^2 + μ*(b u)^2)
      (-2*w t*(a t)^2-2*μ^2*b t*v^2) t := by
  convert (ha.pow 2).add ((hb.pow 2).const_mul μ) using 1
  ring

theorem large_driver {μ M a b : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hbM : b ≤ M/2) (he : μ*M^2 ≤ a^2+μ*b^2) :
    (√(3*μ)/2)*M ≤ a := by
  refine le_of_sq_le_sq ?_ ha
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [he,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb hbM 2) hμ.le]

def durationBound (μ c C : ℝ) : ℝ := (C + C/c)/(μ*c^2)

/-- Integration of the derivative of w - (C/c) a eliminates the wake exposure. -/
theorem hot_duration {μ c C M s q : ℝ} {w z a b : ℝ → ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hsq : s ≤ q)
    (hwc : ContinuousOn w (Icc s q)) (hac : ContinuousOn a (Icc s q))
    (hw : ∀ t ∈ Ioo s q, HasDerivAt w (μ*(a t)^2-z t*w t) t)
    (ha : ∀ t ∈ Ioo s q, HasDerivAt a (-w t*a t-μ*(b t)^2) t)
    (hwp : ∀ t ∈ Icc s q, 0 ≤ w t)
    (haz : ∀ t ∈ Icc s q, c*M ≤ a t)
    (hzc : ∀ t ∈ Icc s q, z t ≤ C*M)
    (hwq : w q ≤ C*M) (has : a s ≤ M) :
    M*(q-s) ≤ durationBound μ c C := by
  let P := fun t => w t - (C/c)*a t
  let D := fun t => μ*(a t)^2-z t*w t - (C/c)*(-w t*a t-μ*(b t)^2)
  have hd (t : ℝ) (ht : t ∈ Ioo s q) : HasDerivWithinAt P (D t) (Ioi t) t :=
    ((hw t ht).sub ((ha t ht).const_mul (C/c))).hasDerivWithinAt
  have hu (t : ℝ) (ht : t ∈ Ioo s q) : μ*(c*M)^2 ≤ D t := by
    have ht' := Ioo_subset_Icc_self ht
    have hz : z t ≤ C/c * a t := by
      refine (hzc t ht').trans ?_
      simpa only [←mul_assoc, div_mul_cancel₀ _ hc.ne'] using
        mul_le_mul_of_nonneg_left (haz t ht') (by positivity : 0 ≤ C/c)
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_right hz (hwp t ht'),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (haz t ht') 2) hμ.le,
      show 0 ≤ (C/c)*μ*(b t)^2 by positivity]
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hsq
    (show ContinuousOn P (Icc s q) from hwc.sub (continuousOn_const.mul hac))
    hd (continuousOn_const.integrableOn_Icc (μ := volume)) hu
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have hq := (mul_pos hc hM).le.trans (haz q (right_mem_Icc.mpr hsq))
  have hp : P q-P s ≤ (C+C/c)*M := by
    dsimp [P]
    nlinarith only [hwq,hwp s (left_mem_Icc.mpr hsq),
      mul_le_mul_of_nonneg_left has (show 0 ≤ C/c by positivity),
      mul_nonneg (show 0 ≤ C/c by positivity) hq]
  apply (le_div_iff₀ (by positivity : 0 < μ*c^2)).2
  apply le_of_mul_le_mul_right _ hM
  nlinarith only [h.trans hp]

end Obukhov.Astra
