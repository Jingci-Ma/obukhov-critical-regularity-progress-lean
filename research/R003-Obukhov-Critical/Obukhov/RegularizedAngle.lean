import Obukhov.OlderExposure
import Obukhov.PhysicalSaturation

/-! Regularized angular charge: the successor may cross comparison levels
arbitrarily often without restarting the angle. -/
open Set MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

private def regularizedRate (r h x y z w : ℝ) : ℝ :=
  r * (y*(y*x-r^2*w^2)-(x+h)*(z*y-r^2*x^2)) / (y^2+(r*(x+h))^2)

/-- The exact regularized angle derivative, valid even when the active
coordinate vanishes. -/
private theorem regularized_deriv {r h : ℝ} (hr : 0 < r) {x y z w : ℝ → ℝ}
    {t : ℝ} {I : Set ℝ} (hhx : 0 < x t+h)
    (hx : HasDerivWithinAt x (y t*x t-r^2*(w t)^2) I t)
    (hy : HasDerivWithinAt y (z t*y t-r^2*(x t)^2) I t) :
    HasDerivWithinAt (fun s => -Real.arctan (y s/(r*(x s+h))))
      (regularizedRate r h (x t) (y t) (z t) (w t)) I t := by
  have hpos : 0 < r*(x t+h) := mul_pos hr hhx
  have hd := hy.div ((hx.add_const h).const_mul r) hpos.ne'
  have hA := ((Real.hasDerivAt_arctan (y t/(r*(x t+h)))).comp_hasDerivWithinAt t hd).neg
  convert hA using 1
  unfold regularizedRate
  have hq : 0 < 1+(y t/(r*(x t+h)))^2 := by positivity
  have hsum : 0 < (y t)^2+(r*(x t+h))^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hpos)
  field_simp [hq.ne',hsum.ne',hpos.ne',hr.ne',hhx.ne']
  ring

private theorem regularized_rate_lower {r h x y z w : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hx : 0 ≤ x) :
    r*(x-h) - |z|/2 - r^2*w^2/(2*(x+h)) ≤ regularizedRate r h x y z w := by
  let u := x+h
  have hu : 0 < u := add_pos_of_nonneg_of_pos hx hh
  let D := y^2+(r*u)^2
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hr hu))
  have hY : 2*r*u*|y| ≤ D := by
    dsimp [D]
    rw [← sq_abs y]
    nlinarith only [sq_nonneg (|y|-r*u)]
  have hz : r*u*y*z ≤ (D*|z|)/2 := by
    have ha : 0 ≤ r*u := (mul_pos hr hu).le
    have hh' := mul_le_mul_of_nonneg_left (le_abs_self (y*z)) ha
    rw [abs_mul] at hh'
    have hsz := mul_le_mul_of_nonneg_right hY (abs_nonneg z)
    nlinarith only [hh', hsz]
  have hw : r*y*r^2*w^2 ≤ D*(r^2*w^2/(2*u)) := by
    have hY' : 2*r*u*y ≤ D :=
      (mul_le_mul_of_nonneg_left (le_abs_self y) (by positivity)).trans hY
    have hdiv : r*y ≤ D/(2*u) := by
      apply (le_div_iff₀ (by positivity)).2
      convert hY' using 1
      ring
    have hm := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ r^2*w^2 by positivity)
    calc
      r*y*r^2*w^2 = (r*y)*(r^2*w^2) := by ring
      _ ≤ (D/(2*u))*(r^2*w^2) := hm
      _ = D*(r^2*w^2/(2*u)) := by ring
  have hmain : r*(x-h)*D ≤ r*(y^2*x+u*(r^2*x^2)) := by
    have he : r*(y^2*x+u*(r^2*x^2))-r*(x-h)*D = r*(r^2*u*h^2+h*y^2) := by
      dsimp [D,u]
      ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  unfold regularizedRate
  change r*(x-h) - |z|/2 - r^2*w^2/(2*u) ≤
    r * (y*(y*x-r^2*w^2)-u*(z*y-r^2*x^2))/D
  apply (le_div_iff₀ hD).2
  nlinarith only [hz,hw,hmain]

private def logCorrection (d h x : ℝ) : ℝ :=
  d/(1-d)*(Real.log (x+d*h)-Real.log (x+h))

private theorem logCorrection_deriv {d h : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hh : 0 < h) {x : ℝ → ℝ} {v t : ℝ} {I : Set ℝ}
    (hx0 : 0 ≤ x t) (hx : HasDerivWithinAt x v I t) :
    HasDerivWithinAt (fun s => logCorrection d h (x s))
      ((d*h/((x t+d*h)*(x t+h)))*v) I t := by
  have h1 := add_pos_of_nonneg_of_pos hx0 hh
  have h2 := add_pos_of_nonneg_of_pos hx0 (mul_pos hd0 hh)
  have hA := (((hx.add_const (d*h)).log h2.ne').sub
    ((hx.add_const h).log h1.ne')).const_mul (d/(1-d))
  convert hA using 1
  field_simp [h1.ne',h2.ne',ne_of_gt (sub_pos.mpr hd1)]
  ring

private theorem logCorrection_range {d h x : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hh : 0 < h) (hx : 0 ≤ x) :
    logCorrection d h x ∈ Icc (d/(1-d)*Real.log d) 0 := by
  have h1 := add_pos_of_nonneg_of_pos hx hh
  have h2 := add_pos_of_nonneg_of_pos hx (mul_pos hd0 hh)
  have hq : 0 < (x+d*h)/(x+h) := div_pos h2 h1
  have hq0 : d ≤ (x+d*h)/(x+h) := (le_div_iff₀ h1).2 (by nlinarith [mul_nonneg hx (sub_nonneg.mpr hd1.le)])
  have hq1 : (x+d*h)/(x+h) ≤ 1 := (div_le_one h1).2 (by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hd1.le)])
  have hcoef : 0 ≤ d/(1-d) := div_nonneg hd0.le (sub_nonneg.mpr hd1.le)
  unfold logCorrection
  rw [←Real.log_div h2.ne' h1.ne']
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hd0 hq0) hcoef,
    mul_nonpos_of_nonneg_of_nonpos hcoef (Real.log_nonpos hq.le hq1)⟩

private theorem regularized_leak {r d h x y w : ℝ} (hd0 : 0 < d)
    (hh : 0 < h) (hx : 0 ≤ x) :
    r^2*w^2/(x+h) ≤ d*max y 0 + r^2*x*w^2/(d*h^2) -
      (d*h/((x+d*h)*(x+h)))*(y*x-r^2*w^2) := by
  let u := x+h
  let v := x+d*h
  have hu : 0 < u := add_pos_of_nonneg_of_pos hx hh
  have hv : 0 < v := add_pos_of_nonneg_of_pos hx (mul_pos hd0 hh)
  have hg : 0 < d*h^2 := mul_pos hd0 (sq_pos_of_pos hh)
  have h₁ : (d*h*x)/(v*u) ≤ d := by
    apply (div_le_iff₀ (mul_pos hv hu)).2
    have hxu : x ≤ v := le_add_of_nonneg_right (mul_nonneg hd0.le hh.le)
    have hhu : h ≤ u := le_add_of_nonneg_left hx
    have ht := mul_le_mul hxu hhu hh.le hv.le
    have hm := mul_le_mul_of_nonneg_left ht hd0.le
    linarith only [hm]
  have h₂ : x/(v*u) ≤ x/(d*h^2) := by
    apply div_le_div_of_nonneg_left hx hg
    have ht := mul_le_mul (le_add_of_nonneg_left hx : d*h ≤ v)
      (le_add_of_nonneg_left hx : h ≤ u) hh.le hv.le
    linarith only [ht]
  have h₁' : (d*h*x)/(v*u)*y ≤ d*max y 0 := by
    have hnon : 0 ≤ (d*h*x)/(v*u) := by positivity
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hnon).trans
      (mul_le_mul_of_nonneg_right h₁ (le_max_right _ _))
  have h₂' := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ r^2*w^2 by positivity)
  change r^2*w^2/u ≤ _ - (d*h/(v*u))*(y*x-r^2*w^2)
  have he : r^2*w^2/u + (d*h/(v*u))*(y*x-r^2*w^2) =
      (d*h*x)/(v*u)*y + (x/(v*u))*(r^2*w^2) := by
    field_simp [hv.ne',hu.ne']
    dsimp [v]
    ring
  have hrew : x/(d*h^2)*(r^2*w^2) = r^2*x*w^2/(d*h^2) := by ring
  rw [hrew] at h₂'
  linarith only [he,h₁',h₂']


/-- A single angular budget for the entire interval, not one budget per
successor-comparison component. The intermediate and older coordinates
may have either sign. The last integrand is the actual outward-flux
factor and its coefficient is controlled by the regularization scale. -/
theorem regularized_angle_flux_budget {r d h a b : ℝ}
    (hr : 0 < r) (hd0 : 0 < d) (hd1 : d < 1) (hh : 0 < h) (hab : a ≤ b)
    {x y z w : ℝ → ℝ}
    (hzc : ContinuousOn z (Icc a b)) (hwc : ContinuousOn w (Icc a b))
    (hx0 : ∀ t ∈ Icc a b, 0 ≤ x t)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (y t*x t-r^2*(w t)^2) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (z t*y t-r^2*(x t)^2) (Icc a b) t) :
    (∫ t in a..b, r*(x t-h) - |z t|/2 - d*max (y t) 0/2 -
      r^2*x t*(w t)^2/(2*(d*h^2))) ≤ Real.pi - (d/(1-d)*Real.log d)/2 := by
  let A := fun t => -Real.arctan (y t/(r*(x t+h))) - logCorrection d h (x t)/2
  let G := fun t => (d*h/((x t+d*h)*(x t+h)))*(y t*x t-r^2*(w t)^2)
  let V := fun t => regularizedRate r h (x t) (y t) (z t) (w t) - G t/2
  have hxh (t : ℝ) (ht : t ∈ Icc a b) : 0 < x t+h := add_pos_of_nonneg_of_pos (hx0 t ht) hh
  have hxd (t : ℝ) (ht : t ∈ Icc a b) : 0 < x t+d*h :=
    add_pos_of_nonneg_of_pos (hx0 t ht) (mul_pos hd0 hh)
  have hA (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt A (V t) (Icc a b) t :=
    (regularized_deriv hr (hxh t ht) (hx t ht) (hy t ht)).sub
      ((logCorrection_deriv hd0 hd1 hh (hx0 t ht) (hx t ht)).div_const 2)
  have hAc : ContinuousOn A (Icc a b) := fun t ht => (hA t ht).continuousWithinAt
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hxhc : ContinuousOn (fun t => x t+h) (Icc a b) := hxc.add continuousOn_const
  have hxdc : ContinuousOn (fun t => x t+d*h) (Icc a b) := hxc.add continuousOn_const
  have hGc : ContinuousOn G (Icc a b) := by
    unfold G
    exact (continuousOn_const.div (hxdc.mul hxhc) (fun t ht =>
      (mul_pos (hxd t ht) (hxh t ht)).ne')).mul
      ((hyc.mul hxc).sub (continuousOn_const.mul (hwc.pow 2)))
  have hRc : ContinuousOn (fun t => regularizedRate r h (x t) (y t) (z t) (w t)) (Icc a b) := by
    unfold regularizedRate
    exact (continuousOn_const.mul
      ((hyc.mul ((hyc.mul hxc).sub (continuousOn_const.mul (hwc.pow 2)))).sub
        (hxhc.mul ((hzc.mul hyc).sub (continuousOn_const.mul (hxc.pow 2)))))).div
      ((hyc.pow 2).add ((continuousOn_const.mul hxhc).pow 2))
      (fun t ht => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hr (hxh t ht)))).ne')
  have hVc : ContinuousOn V (Icc a b) := hRc.sub (hGc.div_const 2)
  let f := fun t => r*(x t-h) - |z t|/2 - d*max (y t) 0/2 -
      r^2*x t*(w t)^2/(2*(d*h^2))
  have hmax : Continuous (fun xy : ℝ × ℝ => max xy.1 xy.2) := continuous_fst.max continuous_snd
  have hfc : ContinuousOn f (Icc a b) :=
    (((continuousOn_const.mul (hxc.sub continuousOn_const)).sub (hzc.abs.div_const 2)).sub
      ((continuousOn_const.mul (hmax.comp_continuousOn (hyc.prodMk continuousOn_const))).div_const 2)).sub
        (((continuousOn_const.mul hxc).mul (hwc.pow 2)).div_const _)
  have hle (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ V t := by
    have hR := regularized_rate_lower (y := y t) (z := z t) (w := w t) hr hh (hx0 t ht)
    have hP := regularized_leak (r := r) (y := y t) (w := w t) hd0 hh (hx0 t ht)
    have he : r^2*(w t)^2/(2*(x t+h)) = (r^2*(w t)^2/(x t+h))/2 := by
      rw [div_div, mul_comm (x t+h) 2]
    have he' : r^2*x t*(w t)^2/(2*(d*h^2)) = (r^2*x t*(w t)^2/(d*h^2))/2 := by
      rw [div_div, mul_comm (d*h^2) 2]
    dsimp [f,V,G]
    rw [he'] ; rw [he] at hR
    linarith only [hR,hP]
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hfFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc
    (fun t ht => (hA t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hVc.intervalIntegrable_of_Icc hab)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hfc.intervalIntegrable_of_Icc hab) (hVc.intervalIntegrable_of_Icc hab) hle
  rw [hfFTC] at hmono
  have hga := (logCorrection_range (x := x a) hd0 hd1 hh (hx0 a ha)).2
  have hgb := (logCorrection_range (x := x b) hd0 hd1 hh (hx0 b hb)).1
  have hθa := Real.arctan_lt_pi_div_two (y a/(r*(x a+h)))
  have hθb := Real.neg_pi_div_two_lt_arctan (y b/(r*(x b+h)))
  dsimp [A] at hmono
  linarith only [hmono,hga,hgb,hθa,hθb]


/-- On a proper active-shell window the cost of arbitrary successor
switching is paid by the *net increase* of the physical suffix, rather
than by the number of comparison crossings. -/
theorem active_window_regularized_angle_budget {μ d h a b T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hd0 : 0 < d) (hd1 : d < 1) (hh : 0 < h)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ)
    (hn : ∀ t ∈ Icc a b, Z t (k+2) ≤ 0) :
    let r := Real.sqrt μ
    let B := fun t => μ^(k+3)*frozenTailEnergy μ (k+3) (Z t)
    r*(∫ t in a..b, -(Z t (k+2))) ≤
      Real.pi - (d/(1-d)*Real.log d)/2 + (r*h)*(b-a) +
        (∫ t in a..b, |Z t k|)/2 + (d/2)*(∫ t in a..b, negPart (Z t) (k+1)) +
        (B b-B a)/(4*d*h^2*(r^(k+2))^2) := by
  intro r B
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr2 : r^2 = μ := Real.sq_sqrt hμ.le
  let x := fun t => -(Z t (k+2))
  let y := fun t => -(Z t (k+1))
  let z := fun t => -(Z t k)
  let w := fun t => Z t (k+3)
  have hsol (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
    (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ hu => ⟨ha.trans hu.1,hu.2.trans_lt hb⟩)
  have hzc : ContinuousOn Z (Icc a b) := fun t ht => (hsol t ht).continuousWithinAt
  have hi (j : ℕ) : ContinuousOn (fun u => Z u j) (Icc a b) :=
    (coord j).continuous.comp_continuousOn hzc
  have hx (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt x (y t*x t-r^2*(w t)^2) (Icc a b) t := by
    have he := (hasDerivWithinAt_coord (hsol t ht) (k+2)).neg
    convert he using 1
    simp only [x,y,w,hr2,F_apply,prev_succ]
    ring
  have hy (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt y (z t*y t-r^2*(x t)^2) (Icc a b) t := by
    have he := (hasDerivWithinAt_coord (hsol t ht) (k+1)).neg
    convert he using 1
    simp only [x,y,z,hr2,F_apply,prev_succ]
    ring
  have hc := regularized_angle_flux_budget hr hd0 hd1 hh hab ((hi k).neg) (hi (k+3))
    (x := x) (y := y) (fun t ht => neg_nonneg.mpr (hn t ht)) hx hy
  have hxC : ContinuousOn x (Icc a b) := (hi (k+2)).neg
  have he : ContinuousOn (fun t => r*(x t-h)) (Icc a b) :=
    continuousOn_const.mul (hxC.sub continuousOn_const)
  have hzC : ContinuousOn (fun t => |z t|/2) (Icc a b) := (hi k).neg.abs.div_const _
  have hmax : Continuous (fun xy : ℝ × ℝ => max xy.1 xy.2) := continuous_fst.max continuous_snd
  have hyC : ContinuousOn (fun t => d*max (y t) 0/2) (Icc a b) :=
    (continuousOn_const.mul (hmax.comp_continuousOn (((hi (k+1)).neg).prodMk continuousOn_const))).div_const _
  have hwC : ContinuousOn (fun t => r^2*x t*(w t)^2/(2*(d*h^2))) (Icc a b) :=
    (((continuousOn_const.mul hxC).mul ((hi (k+3)).pow 2))).div_const _
  rw [intervalIntegral.integral_sub (((he.sub hzC).sub hyC).intervalIntegrable_of_Icc hab)
    (hwC.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_sub ((he.sub hzC).intervalIntegrable_of_Icc hab)
      (hyC.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_sub (he.intervalIntegrable_of_Icc hab)
      (hzC.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul] at hc
  have hxcInt : IntervalIntegrable x volume a b := hxC.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub hxcInt (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul] at hc
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hc
  have hBB := physical_suffix_flux_identity hμ.le hμ1 hZ ha hab hb (k+2)
  change B b-B a = ∫ t in a..b, 2*x t*(r^(k+3)*w t)^2 at hBB
  have hsplit : (∫ t in a..b, r^2*x t*(w t)^2) =
      (B b-B a)/(2*(r^(k+2))^2) := by
    rw [hBB]
    have hi' : (∫ t in a..b, 2*x t*(r^(k+3)*w t)^2) =
        ∫ t in a..b, (2*(r^(k+2))^2)*(r^2*x t*(w t)^2) := by
      apply intervalIntegral.integral_congr
      intro t _
      rw [show k+3 = (k+2)+1 by omega, pow_succ]
      ring
    rw [hi', intervalIntegral.integral_const_mul]
    field_simp [hr.ne']
  have hflux : (∫ t in a..b, r^2*x t*(w t)^2)/(2*(d*h^2)) =
      (B b-B a)/(4*d*h^2*(r^(k+2))^2) := by
    rw [hsplit, div_div]
    congr 1
    ring
  rw [hflux] at hc
  simp only [x,y,z,abs_neg,negPart] at hc ⊢
  linarith only [hc]

end Obukhov
