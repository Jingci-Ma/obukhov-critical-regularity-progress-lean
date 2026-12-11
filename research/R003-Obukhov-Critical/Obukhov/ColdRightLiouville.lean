import Obukhov.JointOlderSpike

/-!
# Cold-right three-shell budget and forward exclusion

A bounded older shell cannot indefinitely maintain a nonvanishing tip over
a cold right side if the middle shell stays nonnegative. The finite estimate
also covers a fixed negative sign of the middle shell with a positive
lower bound on the tip.
-/

open Set
open scoped Real

set_option autoImplicit false

noncomputable section
namespace Obukhov

private lemma coldRight_affine_bound {f f' : ℝ → ℝ} {a b K : ℝ}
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

/-- Quantitative finite interval budget for a cold or nearly cold right.
For a negative middle shell the same estimate follows by changing the
sign of the logarithmic term, without a worse leakage cost. -/
theorem coldRight_sign_segment_budget {μ a b α B η σ : ℝ}
    (hμ : 0 ≤ μ) (hab : a ≤ b) (hα : 0 < α) (hB : 0 ≤ B)
    (_hη : 0 ≤ η) (hσ : σ = 1 ∨ σ = -1)
    {v w y z : ℝ → ℝ}
    (hv0 : ∀ t ∈ Icc a b, α ≤ v t) (hwσ : ∀ t ∈ Icc a b, 0 ≤ σ*w t)
    (hy : ∀ t ∈ Icc a b, |y t| ≤ B) (hz : ∀ t ∈ Icc a b, |z t| ≤ η)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (y t*w t-μ*v t^2) (Icc a b) t) :
    (μ*α^2-B*μ*η^2/α)*(b-a) ≤ w a-w b+σ*B*(Real.log (v b)-Real.log (v a)) := by
  let f : ℝ → ℝ := fun t => w t-σ*B*Real.log (v t)
  let g : ℝ → ℝ := fun t => (y t-σ*B)*w t-μ*v t^2+σ*B*μ*z t^2/v t
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
    intro t ht
    have hvpos := hα.trans_le (hv0 t ht)
    have hlog := (Real.hasDerivAt_log hvpos.ne').comp_hasDerivWithinAt t (hv t ht)
    have hh := (hw t ht).sub (hlog.const_mul (σ*B))
    convert hh using 1
    dsimp [g]
    field_simp [hvpos.ne']
    ring
  have hvol : ∀ t ∈ Icc a b, g t ≤ -(μ*α^2-B*μ*η^2/α) := by
    intro t ht
    have hvpos := hα.trans_le (hv0 t ht)
    have hV2 := pow_le_pow_left₀ hα.le (hv0 t ht) 2
    have hV3 := mul_le_mul_of_nonneg_left hV2 hμ
    have hz2 : z t^2 ≤ η^2 := by
      rw [← sq_abs (z t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz t ht) 2
    have hzterm : B*μ*z t^2/v t ≤ B*μ*η^2/α := calc
      _ ≤ B*μ*η^2/v t := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz2 (mul_nonneg hB hμ)) hvpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hα (hv0 t ht)
    rcases hσ with rfl | rfl
    · have hw0 : 0 ≤ w t := by simpa using hwσ t ht
      have hy0 : y t ≤ B := (le_abs_self _).trans (hy t ht)
      have hM := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy0) hw0
      dsimp [g]
      simp only [one_mul]
      calc
        _ ≤ 0-μ*α^2+B*μ*η^2/α := add_le_add (sub_le_sub hM hV3) hzterm
        _ = _ := by ring
    · have hw0 : w t ≤ 0 := by simpa using hwσ t ht
      have hy0 : -B ≤ y t := (abs_le.mp (hy t ht)).1
      have hM := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ y t+B by linarith) hw0
      have hZ0 : 0 ≤ B*μ*z t^2/v t := by positivity
      have hLeak0 : 0 ≤ B*μ*η^2/α := by positivity
      dsimp [g]
      simp only [neg_mul,one_mul,sub_neg_eq_add,neg_div]
      calc
        _ ≤ 0-μ*α^2+B*μ*η^2/α := add_le_add (sub_le_sub hM hV3)
          ((neg_nonpos.mpr hZ0).trans hLeak0)
        _ = _ := by ring
  have h := coldRight_affine_bound hab (fun t ht => (hd t ht).continuousWithinAt) hd hvol
  dsimp [f] at h
  linarith only [h]

/-- On a truly cold right with nonnegative middle shell, the duration is
bounded by depletion of the middle shell plus a logarithmic charge. -/
theorem coldRight_nonnegative_budget {μ a b α B : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b)
    (hα : 0 < α) (hB : 0 ≤ B)
    {v w y : ℝ → ℝ}
    (hv0 : ∀ t ∈ Icc a b, α ≤ v t) (hw0 : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hy : ∀ t ∈ Icc a b, |y t| ≤ B)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t*v t) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (y t*w t-μ*v t^2) (Icc a b) t) :
    μ*α^2*(b-a) ≤ w a-w b+B*(Real.log (v b)-Real.log (v a)) := by
  simpa using coldRight_sign_segment_budget
    (σ := 1) (z := fun _ => 0) hμ hab hα hB (η := 0) (le_refl 0) (Or.inl rfl) hv0
    (fun t ht => by simpa using hw0 t ht) hy (fun _ _ => by norm_num)
    (fun t ht => by simpa using hv t ht) hw

/-- No forward-complete cold-right three-shell trajectory has a positive
bounded tip, a permanently nonnegative middle shell, and a bounded older
shell. The tip has no forward-pressure term. -/
theorem no_forward_nonnegative_coldRight {μ B C : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    {v w y : ℝ → ℝ} (hV : ∀ t ∈ Ici (0:ℝ), 0 < v t ∧ v t ≤ C)
    (hW : ∀ t ∈ Ici (0:ℝ), 0 ≤ w t) (hY : ∀ t ∈ Ici (0:ℝ), |y t| ≤ B)
    (hv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt v (w t*v t) (Ici 0) t)
    (hw : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt w (y t*w t-μ*v t^2) (Ici 0) t) :
    False := by
  let α := v 0
  have hα : 0 < α := (hV 0 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).1
  have hC : 0 < C := hα.trans_le (hV 0 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).2
  have htip : ∀ t ∈ Ici (0:ℝ), α ≤ v t := by
    intro t ht
    have hD : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun u => -v u) (-(w s*v s)) (Icc 0 t) s :=
      fun s hs => ((hv s hs.1).mono Icc_subset_Ici_self).neg
    have hcomp := coldRight_affine_bound ht
      (fun s hs => (hD s hs).continuousWithinAt) hD
      (fun s hs => neg_nonpos.mpr (mul_nonneg (hW s hs.1) (hV s hs.1).1.le))
    dsimp [α]
    linarith
  let D := w 0+B*(Real.log C-Real.log α)
  have hD : 0 ≤ D := by
    have hlog := Real.log_le_log hα (hV 0 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).2
    exact add_nonneg (hW 0 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)) (mul_nonneg hB (sub_nonneg.mpr hlog))
  let b := (D+1)/(μ*α^2)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hI := coldRight_nonnegative_budget hμ.le hb hα hB
    (fun t ht => htip t ht.1) (fun t ht => hW t ht.1) (fun t ht => hY t ht.1)
    (fun t ht => (hv t ht.1).mono Icc_subset_Ici_self)
    (fun t ht => (hw t ht.1).mono Icc_subset_Ici_self)
  have hlog := Real.log_le_log (hV b hb).1 (hV b hb).2
  have hI' : μ*α^2*b ≤ D := by
    have hmul := mul_le_mul_of_nonneg_left hlog hB
    dsimp [D,α] at *
    linarith [hW b hb]
  have hprod : μ*α^2*b = D+1 := by
    dsimp [b]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (show μ*α^2 ≠ 0 from (mul_pos hμ (sq_pos_of_pos hα)).ne')
  rw [hprod] at hI'
  linarith

/-- Finite active-interval obstruction allowing a single sign switch of the
middle shell. For fixed normalized amplitude bounds and sufficiently small
cold-right pressure, the active interval cannot be arbitrarily long. -/
theorem coldRight_switch_budget {μ a c b α V W B η : ℝ}
    (hμ : 0 ≤ μ) (hac : a ≤ c) (hcb : c ≤ b) (hα : 0 < α) (hB : 0 ≤ B)
    (hη : 0 ≤ η) {v w y z : ℝ → ℝ}
    (hv0 : ∀ t ∈ Icc a b, α ≤ v t) (hvU : ∀ t ∈ Icc a b, v t ≤ V)
    (hwU : ∀ t ∈ Icc a b, |w t| ≤ W)
    (hwL : ∀ t ∈ Icc a c, 0 ≤ w t) (hwR : ∀ t ∈ Icc c b, w t ≤ 0)
    (hy : ∀ t ∈ Icc a b, |y t| ≤ B) (hz : ∀ t ∈ Icc a b, |z t| ≤ η)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (y t*w t-μ*v t^2) (Icc a b) t) :
    (μ*α^2-B*μ*η^2/α)*(b-a) ≤ 2*W+2*B*(Real.log V-Real.log α) := by
  have hL := Icc_subset_Icc_right (a := a) hcb
  have hR := Icc_subset_Icc_left (b := b) hac
  have h₁ := coldRight_sign_segment_budget (σ := 1) hμ hac hα hB hη (Or.inl rfl)
    (fun t ht => hv0 t (hL ht)) (fun t ht => by simpa using hwL t ht)
    (fun t ht => hy t (hL ht)) (fun t ht => hz t (hL ht))
    (fun t ht => (hv t (hL ht)).mono hL) (fun t ht => (hw t (hL ht)).mono hL)
  have h₂ := coldRight_sign_segment_budget (σ := -1) hμ hcb hα hB hη (Or.inr rfl)
    (fun t ht => hv0 t (hR ht)) (fun t ht => by simpa using hwR t ht)
    (fun t ht => hy t (hR ht)) (fun t ht => hz t (hR ht))
    (fun t ht => (hv t (hR ht)).mono hR) (fun t ht => (hw t (hR ht)).mono hR)
  have hab := hac.trans hcb
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hc : c ∈ Icc a b := ⟨hac,hcb⟩
  have ha' := mul_le_mul_of_nonneg_left (Real.log_le_log hα (hv0 a ha)) hB
  have hb' := mul_le_mul_of_nonneg_left (Real.log_le_log hα (hv0 b hb)) hB
  have hc' := mul_le_mul_of_nonneg_left (Real.log_le_log (hα.trans_le (hv0 c hc)) (hvU c hc)) hB
  have hWa : w a ≤ W := (le_abs_self _).trans (hwU a ha)
  have hWb : -w b ≤ W := (neg_le_abs _).trans (hwU b hb)
  linarith only [h₁,h₂,ha',hb',hc',hWa,hWb]


/-- A sign-persistent real-valued middle shell has either fixed sign or a
proper split into nonnegative and nonpositive phases. -/
private lemma coldRight_split_sign {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Icc a b))
    (hPersist : ∀ r ∈ Icc a b, w r ≤ 0 → ∀ t ∈ Icc r b, w t ≤ 0) :
    (∀ t ∈ Icc a b, 0 ≤ w t) ∨ (∀ t ∈ Icc a b, w t ≤ 0) ∨
      ∃ c ∈ Icc a b, (∀ t ∈ Icc a c, 0 ≤ w t) ∧ (∀ t ∈ Icc c b, w t ≤ 0) := by
  by_cases ha : w a ≤ 0
  · exact Or.inr (Or.inl (hPersist a (left_mem_Icc.mpr hab) ha))
  by_cases hex : ∃ t ∈ Icc a b, w t ≤ 0
  · let K : Set ℝ := Icc a b ∩ w ⁻¹' Iic 0
    have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hwc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    have hne : K.Nonempty := by rcases hex with ⟨t,ht,ht'⟩; exact ⟨t,ht,ht'⟩
    obtain ⟨c,hc,hmin⟩ := hK.exists_isLeast hne
    have hcI : c ∈ Icc a b := hc.1
    have hc0 : w c ≤ 0 := hc.2
    have hc' : w c = 0 := by
      have hz : (0:ℝ) ∈ Icc (w c) (w a) := ⟨hc0,(lt_of_not_ge ha).le⟩
      obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hcI.1
        (hwc.mono (Icc_subset_Icc_right hcI.2)) hz
      have hsK : s ∈ K := ⟨Icc_subset_Icc_right hcI.2 hs,hs'.le⟩
      have heq : s=c := hs.2.antisymm (hmin hsK)
      simpa [heq] using hs'
    refine Or.inr (Or.inr ⟨c,hcI,fun t ht => ?_,hPersist c hcI hc0⟩)
    rcases ht.2.lt_or_eq with hlt | heq
    · by_contra! hn
      have htK : t ∈ K := ⟨⟨ht.1,ht.2.trans hcI.2⟩,hn.le⟩
      exact (not_le_of_gt hlt) (hmin htK)
    · rw [heq,hc']
  · push_neg at hex
    exact Or.inl (fun t ht => (hex t ht).le)

/-- Cold-right mass budget on a bounded active segment when the middle
coordinate cannot switch back to positive. No explicit switching instant is
an input. -/
theorem coldRight_persistent_mass_budget {μ a b α V W B η : ℝ}
    (hμ : 0 ≤ μ) (hab : a ≤ b) (hα : 0 < α) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hSlope : 0 ≤ μ*α^2-B*μ*η^2/α) {v w y z : ℝ → ℝ}
    (hv0 : ∀ t ∈ Icc a b, α ≤ v t) (hvU : ∀ t ∈ Icc a b, v t ≤ V)
    (hwU : ∀ t ∈ Icc a b, |w t| ≤ W)
    (hPersist : ∀ r ∈ Icc a b, w r ≤ 0 → ∀ t ∈ Icc r b, w t ≤ 0)
    (hy : ∀ t ∈ Icc a b, |y t| ≤ B) (hz : ∀ t ∈ Icc a b, |z t| ≤ η)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w (y t*w t-μ*v t^2) (Icc a b) t) :
    (μ*α^2-B*μ*η^2/α)*(∫ t in a..b, v t) ≤ V*(2*W+2*B*(Real.log V-Real.log α)) := by
  let K := μ*α^2-B*μ*η^2/α
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hVpos : 0 < V := hα.trans_le ((hv0 a ha).trans (hvU a ha))
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hwU a ha)
  have hlog : 0 ≤ Real.log V-Real.log α := sub_nonneg.mpr
    (Real.log_le_log hα ((hv0 a ha).trans (hvU a ha)))
  have hbound : K*(b-a) ≤ 2*W+2*B*(Real.log V-Real.log α) := by
    rcases coldRight_split_sign hab (fun t ht => (hw t ht).continuousWithinAt) hPersist with hL | hR | ⟨c,hc,hL,hR⟩
    · have h := coldRight_sign_segment_budget (σ := 1) hμ hab hα hB hη (Or.inl rfl) hv0
        (fun t ht => by simpa using hL t ht) hy hz hv hw
      have ha' := mul_le_mul_of_nonneg_left (Real.log_le_log hα (hv0 a ha)) hB
      have hb' := mul_le_mul_of_nonneg_left
        (Real.log_le_log (hα.trans_le (hv0 b hb)) (hvU b hb)) hB
      have hWa := (le_abs_self _).trans (hwU a ha)
      have hWb := (neg_le_abs _).trans (hwU b hb)
      dsimp only [K]
      linarith [mul_nonneg hB hlog]
    · have h := coldRight_sign_segment_budget (σ := -1) hμ hab hα hB hη (Or.inr rfl) hv0
        (fun t ht => by simpa using hR t ht) hy hz hv hw
      have hb' := mul_le_mul_of_nonneg_left (Real.log_le_log hα (hv0 b hb)) hB
      have ha' := mul_le_mul_of_nonneg_left
        (Real.log_le_log (hα.trans_le (hv0 a ha)) (hvU a ha)) hB
      have hWa := (le_abs_self _).trans (hwU a ha)
      have hWb := (neg_le_abs _).trans (hwU b hb)
      dsimp only [K]
      linarith [mul_nonneg hB hlog]
    · exact coldRight_switch_budget hμ hc.1 hc.2 hα hB hη hv0 hvU hwU hL hR hy hz hv hw
  have hVc : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousWithinAt
  have hI : IntervalIntegrable v MeasureTheory.volume a b :=
    (by simpa only [uIcc_of_le hab] using hVc : ContinuousOn v (uIcc a b)).intervalIntegrable
  have hm := intervalIntegral.integral_mono_on hab hI
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b :
      IntervalIntegrable (fun _ : ℝ => V) MeasureTheory.volume a b) hvU
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  calc
    _ ≤ K*((b-a)*V) := mul_le_mul_of_nonneg_left hm hSlope
    _ = V*(K*(b-a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hVpos.le

end Obukhov
