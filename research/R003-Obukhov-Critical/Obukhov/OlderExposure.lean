import Obukhov.ExposureSummability

/-!
# An older-shell charge from the signed pair angle

The angle uses the next (positive) magnitude in the denominator, so the
intermediate signed coordinate may cross zero. This is a local estimate and
does not imply general critical regularity.
-/

open Set
open scoped Real

set_option autoImplicit false

noncomputable section

namespace Obukhov

/-- Signed coefficient in the angular equation for an adjacent pair. -/
def olderAngleCoeff (s w v : ℝ) : ℝ := (s*w*v) / (w^2+(s*v)^2)

private lemma olderAngleCoeff_abs {s w v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    |olderAngleCoeff s w v| ≤ 1/2 := by
  have hd : 0 < w^2+(s*v)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  unfold olderAngleCoeff
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hv,
    ← sq_abs w]
  nlinarith [sq_nonneg (|w| - s*v)]

private lemma older_angle_alg {μ s w v y z : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hμ : s^2 = μ) :
    -(1 / (1 + (w/(s*v))^2) *
      (((y*w-μ*v^2)*(s*v)-w*(s*(w*v-μ*z^2)))/(s*v)^2)) =
    s*v - olderAngleCoeff s w v*y - olderAngleCoeff s w v*μ*z^2/v := by
  have hd : 0 < w^2+(s*v)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hq : 0 < 1 + (w/(s*v))^2 := by positivity
  rw [← hμ]
  unfold olderAngleCoeff
  field_simp [hs.ne', hv.ne', hd.ne', hq.ne']
  ring

/-- Exact pair-angle derivative, with no sign condition on the intermediate
coordinate or on the older shell. The angle is shifted by a constant. -/
theorem older_angle_deriv {μ : ℝ} (hμ : 0 < μ)
    {w v y z : ℝ → ℝ} {t : ℝ} {I : Set ℝ}
    (hv0 : 0 < v t)
    (hw : HasDerivWithinAt w (y t*w t-μ*v t^2) I t)
    (hv : HasDerivWithinAt v (w t*v t-μ*z t^2) I t) :
    HasDerivWithinAt (fun u => -Real.arctan (w u/(Real.sqrt μ*v u)))
      (Real.sqrt μ*v t - olderAngleCoeff (Real.sqrt μ) (w t) (v t)*y t -
        olderAngleCoeff (Real.sqrt μ) (w t) (v t)*μ*z t^2/v t) I t := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hdiv := hw.div (hv.const_mul (Real.sqrt μ)) (mul_pos hs hv0).ne'
  have hd := ((Real.hasDerivAt_arctan (w t/(Real.sqrt μ*v t))).comp_hasDerivWithinAt t hdiv).neg
  rw [older_angle_alg hs hv0 (Real.sq_sqrt hμ.le)] at hd
  exact hd

private lemma older_angle_deriv_lower {μ s w v y z η : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s)
    (hv : 1/2 ≤ v) (_hη : 0 ≤ η) (hz : |z| ≤ η) :
    s*v - |y|/2 - μ*η^2 ≤ s*v - olderAngleCoeff s w v*y - olderAngleCoeff s w v*μ*z^2/v := by
  have hv' : 0 < v := by linarith
  let h := olderAngleCoeff s w v
  have hh := olderAngleCoeff_abs (w := w) hs hv'
  have hy : h*y ≤ |y|/2 := calc
    _ ≤ |h*y| := le_abs_self _
    _ = |h| * |y| := abs_mul _ _
    _ ≤ (1/2)*|y| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ = _ := by ring
  have hzsq : z^2 ≤ η^2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have hle : h ≤ v := (le_abs_self h).trans (hh.trans hv)
  have hLeak : h*μ*z^2/v ≤ μ*η^2 := by
    apply (div_le_iff₀ hv').mpr
    calc
      h*μ*z^2 = h*(μ*z^2) := by ring
      _ ≤ v*(μ*z^2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (μ*η^2)*v := by
        rw [mul_comm (μ*η^2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzsq hμ) hv'.le
  dsimp [h] at hy hLeak
  linarith

/-- Integrated scalar charge on an active window. It remains valid if the
intermediate coordinate crosses zero anywhere in the window. -/
theorem older_charge_scalar {μ a b η : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hη : 0 ≤ η)
    {w v y z : ℝ → ℝ} (hW : Continuous w) (hV : Continuous v) (hY : Continuous y)
    (hv0 : ∀ t ∈ Icc a b, 1/2 ≤ v t) (hz : ∀ t ∈ Icc a b, |z t| ≤ η)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (y t*w t-μ*v t^2) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc a b) t) :
    2*Real.sqrt μ*(∫ t in a..b, v t) - 2*π - 2*μ*η^2*(b-a) ≤ ∫ t in a..b, |y t| := by
  let s := Real.sqrt μ
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  let θ : ℝ → ℝ := fun t => -Real.arctan (w t/(s*v t))
  let J : ℝ → ℝ := fun t => ∫ u in a..t, v u
  let Y : ℝ → ℝ := fun t => ∫ u in a..t, |y u|
  let g : ℝ → ℝ := fun t => s*J t-Y t/2-θ t
  have hθc : ContinuousOn θ (Icc a b) := by
    have hc : ContinuousOn (fun t => w t/(s*v t)) (Icc a b) :=
      hW.continuousOn.div (continuousOn_const.mul hV.continuousOn)
        (fun t ht => (mul_pos hs (by linarith [hv0 t ht])).ne')
    exact (Real.continuous_arctan.comp_continuousOn hc).neg
  have hJ : ∀ t, HasDerivAt J (v t) t := fun t =>
    (hV.integral_hasStrictDerivAt a t).hasDerivAt
  have hY' : ∀ t, HasDerivAt Y |y t| t := fun t =>
    (hY.abs.integral_hasStrictDerivAt a t).hasDerivAt
  have hJc := continuous_iff_continuousAt.mpr fun t => (hJ t).continuousAt
  have hYc := continuous_iff_continuousAt.mpr fun t => (hY' t).continuousAt
  have hg : ContinuousOn g (Icc a b) :=
    ((continuousOn_const.mul hJc.continuousOn).sub (hYc.continuousOn.div_const 2)).sub hθc
  let G : ℝ → ℝ := fun t => s*v t - |y t|/2 -
    (s*v t - olderAngleCoeff s (w t) (v t)*y t - olderAngleCoeff s (w t) (v t)*μ*z t^2/v t)
  have hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (G t) (Ici t) t := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hθ := older_angle_deriv hμ (show 0 < v t by linarith [hv0 t ht']) (hw t ht') (hv t ht')
    have hd := (((hJ t).const_mul s).hasDerivWithinAt.sub
      ((hY' t).div_const 2).hasDerivWithinAt).sub hθ
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hLine : ∀ t, HasDerivAt (fun u => g a + (μ*η^2)*(u-a)) (μ*η^2) t := by
    intro t
    simpa using (((hasDerivAt_id t).sub_const a).const_mul (μ*η^2)).const_add (g a)
  have hFence := image_le_of_deriv_right_le_deriv_boundary hg hg'
    (B := fun t => g a + (μ*η^2)*(t-a)) (B' := fun _ => μ*η^2)
    (by simp) (fun t _ => (hLine t).continuousAt.continuousWithinAt)
    (fun t _ => (hLine t).hasDerivWithinAt)
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have hl := older_angle_deriv_lower hμ.le hs (w := w t) (y := y t) (hv0 t ht') hη (hz t ht')
      dsimp [G]
      linarith) (right_mem_Icc.mpr hab)
  have hg0 : g a = -θ a := by simp [g,J,Y]
  rw [hg0] at hFence
  have hθa : -(π/2) < θ a := by
    dsimp [θ]
    linarith [Real.arctan_lt_pi_div_two (w a/(s*v a))]
  have hθb : θ b < π/2 := by
    dsimp [θ]
    linarith [Real.neg_pi_div_two_lt_arctan (w b/(s*v b))]
  change s*J b-Y b/2-θ b ≤ -θ a+μ*η^2*(b-a) at hFence
  have hgap : θ b - θ a ≤ π := by linarith only [hθa,hθb]
  have hlin : 2*(s*J b)-2*π-2*(μ*η^2*(b-a)) ≤ Y b := by
    linarith only [hFence,hgap]
  dsimp [s,J,Y] at hlin
  convert hlin using 1
  ring

/-- Shell formulation of the active-window charge. Signed intermediate
shell `k+1` may flip; shell `k+2` remains active and the next shell is small. -/
theorem older_charge_active {μ a b η : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hη : 0 ≤ η)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (hV : ∀ t ∈ Icc a b, 1/2 ≤ -(Z t (k+2)))
    (hSmall : ∀ t ∈ Icc a b, |Z t (k+3)| ≤ η) :
    2*Real.sqrt μ*(∫ t in a..b, -(Z t (k+2))) - 2*π - 2*μ*η^2*(b-a) ≤
      ∫ t in a..b, |Z t k| := by
  let U := clampPath hab Z
  have hc := continuous_clampPath hab (fun t ht => (hZ t ht).continuousWithinAt)
  have he : ∀ t ∈ Icc a b, U t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have hCoord (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun u => -(U u (j+1))) (-(F μ (Z t) (j+1))) (Icc a b) t := by
    apply ((hasDerivWithinAt_coord (hZ t ht) (j+1)).neg).congr
      (fun u hu => by rw [he u hu]; rfl) (by rw [he t ht]; rfl)
  have h := older_charge_scalar (w := fun t => -(U t (k+1))) (v := fun t => -(U t (k+2)))
    (y := fun t => -(U t k)) (z := fun t => -(U t (k+3))) hμ hab hη
    ((continuous_coord_comp hc (k+1)).neg) ((continuous_coord_comp hc (k+2)).neg)
    ((continuous_coord_comp hc k).neg)
    (fun t ht => by simpa only [he t ht] using hV t ht)
    (fun t ht => by simpa only [he t ht, abs_neg] using hSmall t ht)
    (fun t ht => by
      have hd := hCoord k t ht
      simp only [F_apply, prev_succ] at hd
      simp only [he t ht]
      convert hd using 1
      ring)
    (fun t ht => by
      have hd := hCoord (k+1) t ht
      simp only [F_apply, prev_succ] at hd
      simp only [he t ht]
      convert hd using 1
      ring)
  have hVeq : (∫ t in a..b, -(U t (k+2))) = ∫ t in a..b, -(Z t (k+2)) :=
    intervalIntegral.integral_congr (fun t ht => by rw [he t (by simpa [uIcc_of_le hab] using ht)])
  have hYeq : (∫ t in a..b, |-(U t k)|) = ∫ t in a..b, |Z t k| :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [he t (by simpa [uIcc_of_le hab] using ht), abs_neg])
  rw [hVeq, hYeq] at h
  exact h

private lemma older_first_hit {a b q : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : f a < q)
    (hex : ∃ t ∈ Icc a b, q ≤ f t) :
    ∃ t ∈ Icc a b, f t = q ∧ ∀ s ∈ Ico a t, f s < q := by
  let H : Set ℝ := Icc a b ∩ f ⁻¹' Ici q
  have hH : IsCompact H := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨τ, hτ, hmin⟩ := hH.exists_isLeast (by rcases hex with ⟨t,ht,ht'⟩; exact ⟨t,ht,ht'⟩)
  have hτ' : τ ∈ Icc a b := hτ.1
  have hq : q ≤ f τ := hτ.2
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hτ'.1 (hf.mono (Icc_subset_Icc_right hτ'.2))
    (show q ∈ Icc (f a) (f τ) from ⟨ha.le,hq⟩)
  have huH : u ∈ H := ⟨Icc_subset_Icc_right hτ'.2 hu, hu'.ge⟩
  have he : u = τ := hu.2.antisymm (hmin huH)
  refine ⟨τ,hτ',by simpa [he] using hu',fun t ht => ?_⟩
  by_contra! hge
  have htH : t ∈ H := ⟨⟨ht.1,ht.2.le.trans hτ'.2⟩,hge⟩
  exact (not_le_of_gt ht.2) (hmin htH)

private lemma older_integrable_sub {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f MeasureTheory.volume c d :=
  (hf.mono (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc hac hdb)).intervalIntegrable

private lemma older_affine_bound {f f' : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, f' t ≤ K) :
    f b - f a ≤ K*(b-a) := by
  have hline : ∀ t, HasDerivAt (fun u => f a+K*(u-a)) K t := by
    intro t
    simpa using (((hasDerivAt_id t).sub_const a).const_mul K).const_add (f a)
  have h := image_le_of_deriv_right_le_deriv_boundary hf
    (fun t ht => (hfd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (B := fun t => f a+K*(t-a)) (B' := fun _ => K) (by simp)
    (fun t _ => (hline t).continuousAt.continuousWithinAt)
    (fun t _ => (hline t).hasDerivWithinAt)
    (fun t ht => hbound t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hab)
  linarith

/-- Stop at the first crossing of one and the following first downcross to
one half. If the intermediate coordinate has flipped by that downcross,
the active magnitude cannot rebound afterwards. -/
theorem older_active_subinterval {μ a b η : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b) (_hη : 0 ≤ η)
    {w v z : ℝ → ℝ} (hVc : ContinuousOn v (Icc a b))
    (hV0 : ∀ t ∈ Icc a b, 0 ≤ v t) (hStart : v a < 1)
    (hMass : b-a < ∫ t in a..b, v t)
    (hSmall : ∀ t ∈ Icc a b, |z t| ≤ η) (hTime : μ*η^2*(b-a) < 1/2)
    (hV : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc a b) t)
    (hPersist : ∀ r ∈ Icc a b, w r < 0 → ∀ t ∈ Icc r b, w t ≤ 0) :
    ∃ c d, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ (∀ t ∈ Icc c d, 1/2 ≤ v t) ∧
      (∫ t in a..b, v t) - (b-a) ≤ ∫ t in c..d, v t := by
  have hex : ∃ t ∈ Icc a b, 1 ≤ v t := by
    by_contra! hn
    have hmono := intervalIntegral.integral_mono_on hab
      (older_integrable_sub hVc le_rfl hab le_rfl)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b :
        IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume a b)
      (fun t ht => (hn t ht).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    exact (not_le_of_gt hMass) hmono
  obtain ⟨c,hc,hc1,hbefore⟩ := older_first_hit hVc hStart hex
  have hb1 : ∀ t ∈ Icc a c, v t ≤ 1 := by
    intro t ht
    rcases ht.2.lt_or_eq with hlt | heq
    · exact (hbefore t ⟨ht.1,hlt⟩).le
    · rw [heq,hc1]
  have existsD : ∃ d ∈ Icc c b, (∀ t ∈ Icc c d, 1/2 ≤ v t) ∧
      (∀ t ∈ Ioo d b, v t ≤ 1) ∧ (d=b ∨ ∀ t ∈ Icc d b, v t ≤ 1) := by
    by_cases hd : ∃ t ∈ Icc c b, v t ≤ 1/2
    · have hex' : ∃ t ∈ Icc c b, -(1/2:ℝ) ≤ -v t := by
        obtain ⟨t,ht,h⟩ := hd
        exact ⟨t,ht,neg_le_neg h⟩
      have hc' : -(v c) < -(1/2:ℝ) := by rw [hc1]; norm_num
      obtain ⟨d,hd,hd1,hdbefore⟩ := older_first_hit
        ((hVc.mono (Icc_subset_Icc_left hc.1)).neg) hc' hex'
      change -v d = -(1/2:ℝ) at hd1
      have hdv : v d = 1/2 := neg_injective hd1
      have hact : ∀ t ∈ Icc c d, 1/2 ≤ v t := by
        intro t ht
        rcases ht.2.lt_or_eq with hlt | heq
        · have h := hdbefore t ⟨ht.1,hlt⟩
          linarith
        · rw [heq,hdv]
      have hder_c : ∀ t ∈ Icc c d,
          HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc c d) t := fun t ht =>
        (hV t (Icc_subset_Icc hc.1 hd.2 ht)).mono (Icc_subset_Icc hc.1 hd.2)
      have hwneg : ∃ r ∈ Icc c d, w r < 0 := by
        by_contra! hw0
        have hDer : ∀ t ∈ Icc c d, HasDerivWithinAt (fun s => -v s)
            (-(w t*v t-μ*z t^2)) (Icc c d) t := fun t ht => (hder_c t ht).neg
        have hbnd : ∀ t ∈ Icc c d, -(w t*v t-μ*z t^2) ≤ μ*η^2 := by
          intro t ht
          have ht' := Icc_subset_Icc hc.1 hd.2 ht
          have hsq : z t^2 ≤ η^2 := by
            rw [← sq_abs (z t)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hSmall t ht') _
          nlinarith [mul_nonneg (hw0 t ht) (hV0 t ht'),mul_le_mul_of_nonneg_left hsq hμ]
        have hcbd := older_affine_bound hd.1 (hVc.mono (Icc_subset_Icc hc.1 hd.2)).neg hDer hbnd
        rw [hdv,hc1] at hcbd
        have hlen : d-c ≤ b-a := by linarith [hc.1,hd.2]
        have hmul := mul_le_mul_of_nonneg_left hlen (show 0 ≤ μ*η^2 by positivity)
        linarith
      obtain ⟨r,hr,hrneg⟩ := hwneg
      have hafter : ∀ t ∈ Icc d b, v t ≤ 1 := by
        intro t ht
        have hder : ∀ s ∈ Icc d t,
            HasDerivWithinAt v (w s*v s-μ*z s^2) (Icc d t) s := fun s hs =>
          (hV s (Icc_subset_Icc (hc.1.trans hd.1) ht.2 hs)).mono
            (Icc_subset_Icc (hc.1.trans hd.1) ht.2)
        have hbnd : ∀ s ∈ Icc d t, w s*v s-μ*z s^2 ≤ 0 := by
          intro s hs
          have hs' := Icc_subset_Icc (hc.1.trans hd.1) ht.2 hs
          have hws := hPersist r (Icc_subset_Icc hc.1 hd.2 hr) hrneg s
            ⟨hr.2.trans hs.1,hs.2.trans ht.2⟩
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hws (hV0 s hs'),mul_nonneg hμ (sq_nonneg (z s))]
        have hh := older_affine_bound ht.1 (hVc.mono (Icc_subset_Icc (hc.1.trans hd.1) ht.2))
          hder hbnd
        rw [hdv] at hh
        linarith
      exact ⟨d,hd,hact,fun t ht => hafter t (Ioo_subset_Icc_self ht),Or.inr hafter⟩
    · push_neg at hd
      exact ⟨b,right_mem_Icc.mpr hc.2,fun t ht => (hd t ht).le,
        fun t ht => (lt_irrefl _ (ht.1.trans ht.2)).elim,Or.inl rfl⟩
  obtain ⟨d,hd,hactive,_,hafter⟩ := existsD
  have hInt_ac := older_integrable_sub hVc le_rfl hc.1 hc.2
  have hInt_cd := older_integrable_sub hVc hc.1 hd.1 hd.2
  have hInt_db := older_integrable_sub hVc (hc.1.trans hd.1) hd.2 le_rfl
  have hfirst := intervalIntegral.integral_add_adjacent_intervals hInt_ac hInt_cd
  have hsecond := intervalIntegral.integral_add_adjacent_intervals (hInt_ac.trans hInt_cd) hInt_db
  have hA : (∫ t in a..c, v t) ≤ c-a := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hc.1 hInt_ac
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a c :
          IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume a c) hb1
  have hB : (∫ t in d..b, v t) ≤ b-d := by
    rcases hafter with rfl | h
    · simp
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hd.2 hInt_db
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) d b :
          IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume d b) h
  exact ⟨c,d,hc.1,hd.1,hd.2,hactive,by linarith [hd.1]⟩

/-- Whole-window older charge, using an active subinterval selected by
stopping times; the intermediate coordinate is allowed to flip. -/
theorem older_charge_window {μ a b η : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hη : 0 ≤ η)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) (k : ℕ)
    (hV0 : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3))) (hStart : -(Z a (k+3)) < 1)
    (hMass : b-a < ∫ t in a..b, -(Z t (k+3)))
    (hSmall : ∀ t ∈ Icc a b, |Z t (k+4)| ≤ η) (hTime : μ*η^2*(b-a) < 1/2) :
    2*Real.sqrt μ*((∫ t in a..b, -(Z t (k+3)))-(b-a)) - 2*π -
      2*μ*η^2*(b-a) ≤ ∫ t in a..b, |Z t (k+1)| := by
  let w : ℝ → ℝ := fun t => -(Z t (k+2))
  let v : ℝ → ℝ := fun t => -(Z t (k+3))
  let z : ℝ → ℝ := fun t => -(Z t (k+4))
  have hc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hVc : ContinuousOn v (Icc a b) := ((coord (k+3)).continuous.comp_continuousOn hc).neg
  have hDer : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc a b) t := by
    intro t ht
    have hd := (hasDerivWithinAt_coord (hZ t ht) (k+3)).neg
    simp only [F_apply, prev_succ] at hd
    convert hd using 1
    dsimp [w,v,z]
    ring
  have hPersist : ∀ r ∈ Icc a b, w r < 0 → ∀ t ∈ Icc r b, w t ≤ 0 := by
    intro r hr hw t ht
    have hsub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
    have hcomp := ahead_le hμ.le ht.1 (fun s hs => (hZ s (hsub hs)).mono hsub) k
    exact hcomp.trans (mul_nonpos_of_nonpos_of_nonneg hw.le (Real.exp_pos _).le)
  obtain ⟨c,d,hac,hcd,hdb,hact,hcost⟩ :=
    older_active_subinterval hμ.le hab hη hVc hV0 hStart hMass
      (fun t ht => by simpa [z] using hSmall t ht) hTime hDer hPersist
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have h := older_charge_active hμ hcd hη
    (fun t ht => (hZ t (hsub ht)).mono hsub) (k+1)
    (fun t ht => by simpa [v, Nat.add_assoc] using hact t ht)
    (fun t ht => by simpa [Nat.add_assoc] using hSmall t (hsub ht))
  simp only [Nat.add_assoc, show 1+2=3 by decide] at h
  let y : ℝ → ℝ := fun t => |Z t (k+1)|
  have hyc : ContinuousOn y (Icc a b) := ((coord (k+1)).continuous.comp_continuousOn hc).abs
  have hInt_ac := older_integrable_sub hyc le_rfl hac (hcd.trans hdb)
  have hInt_cd := older_integrable_sub hyc hac hcd hdb
  have hInt_db := older_integrable_sub hyc (hac.trans hcd) hdb le_rfl
  have hfirst := intervalIntegral.integral_add_adjacent_intervals hInt_ac hInt_cd
  have hsecond := intervalIntegral.integral_add_adjacent_intervals (hInt_ac.trans hInt_cd) hInt_db
  have hpos₁ : 0 ≤ ∫ t in a..c, y t :=
    intervalIntegral.integral_nonneg hac (fun t _ => abs_nonneg (Z t (k+1)))
  have hpos₂ : 0 ≤ ∫ t in d..b, y t :=
    intervalIntegral.integral_nonneg hdb (fun t _ => abs_nonneg (Z t (k+1)))
  have hy : (∫ t in c..d, y t) ≤ ∫ t in a..b, y t := by linarith
  have hcost' := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 2*Real.sqrt μ by positivity)
  have hlen : d-c ≤ b-a := by linarith
  have herror := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 2*μ*η^2 by positivity)
  change 2*Real.sqrt μ*(∫ t in c..d, v t)-2*π-2*μ*η^2*(d-c) ≤ ∫ t in c..d, y t at h
  change 2*Real.sqrt μ*((∫ t in a..b, v t)-(b-a))-2*π-2*μ*η^2*(b-a) ≤ ∫ t in a..b, y t
  linarith only [h,hy,hcost',herror]

end Obukhov

