import Obukhov.ColdPreheatChain

open Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
noncomputable section
namespace Obukhov

private def earlyPulse (μ A t : ℝ) : L2 :=
  (A/Real.sqrt μ) • sharpSol μ ((A/Real.sqrt μ)*(t-2))

private theorem earlyPulse_sol {μ : ℝ} (hμ : 0 < μ) (A t : ℝ) :
    HasDerivAt (earlyPulse μ A) (F μ (earlyPulse μ A t)) t := by
  let c := A/Real.sqrt μ
  have hg : HasDerivAt (fun s : ℝ => c*(s-2)) c t := by
    simpa using ((hasDerivAt_id t).sub_const 2).const_mul c
  have h := ((sharpSol_deriv hμ (c*(t-2))).scomp t hg).const_smul c
  simpa [earlyPulse,c,Function.comp_def,F_smul,pow_two,smul_smul] using h

private theorem earlyPulse_apply_zero {μ : ℝ} (hμ : 0 < μ) (A t : ℝ) :
    earlyPulse μ A t 0 = A*(Real.sinh (A*(t-2))/Real.cosh (A*(t-2))) := by
  have hr := (Real.sqrt_pos.mpr hμ).ne'
  have hx : Real.sqrt μ*(A/Real.sqrt μ*(t-2)) = A*(t-2) := by field_simp
  simp only [earlyPulse,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,sharpSol_zero,shP,hx]
  rw [←mul_assoc,div_mul_cancel₀ _ hr]

private theorem earlyPulse_apply_one {μ : ℝ} (hμ : 0 < μ) (A t : ℝ) :
    earlyPulse μ A t 1 = -(A/Real.sqrt μ)*(1/Real.cosh (A*(t-2))) := by
  have hr := (Real.sqrt_pos.mpr hμ).ne'
  have hx : Real.sqrt μ*(A/Real.sqrt μ*(t-2)) = A*(t-2) := by field_simp
  simp [earlyPulse,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,sharpSol_one,shQ,hx,mul_neg,neg_mul]

private theorem earlyPulse_tail_zero (μ A t : ℝ) :
    frozenTailEnergy μ 2 (earlyPulse μ A t) = 0 := by
  unfold frozenTailEnergy
  convert tsum_zero with n
  have h1 : 2+n ≠ 1 := by omega
  simp [earlyPulse,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,sharpSol_apply,h1]

private theorem sinh_cosh_neg_bound {x : ℝ} (hx : x ≤ -1) :
    (1:ℝ)/2 ≤ -Real.sinh x / Real.cosh x := by
  apply (le_div_iff₀ (Real.cosh_pos _)).2
  rw [Real.cosh_eq,Real.sinh_eq]
  have he : 3 ≤ Real.exp (-2*x) := by
    linarith [Real.add_one_le_exp (-2*x)]
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos x).le
  rw [←Real.exp_add,show -2*x+x = -x by ring] at hh
  linarith only [hh]

/-- There is no datum-independent bound on effective excess from coldness of
the receiving and next suffixes, even with perfect angular concentration
and a globally smooth two-shell solution. The shell here is the boundary
shell; the example does not address a single fixed trajectory's cofinal
preheating chain. The observation interval and terminal clock are fixed. -/
theorem cold_receiver_alone_does_not_bound_effective_excess {μ η H : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hη : 0 < η) :
    ∃ Z : ℝ → L2,
      (∀ t, HasDerivAt Z (F μ (Z t)) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Z t 1 < 0 ∧
        properConeTail μ 2 Z t 1 ≤ η ∧ properConeTail μ 2 Z t 2 = 0 ∧
        (Z t 1)^2/frozenTailEnergy μ 1 (Z t) = 1) ∧
      H < ∫ t in (0:ℝ)..1, effectiveSuffixDose μ Z 0 t - 1/(2-t) := by
  have hr : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hdec := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (16/μ)
  have hdec' : Tendsto (fun A : ℝ => (16/μ)*(A^2*Real.exp (-A))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdec
  obtain ⟨P,hP⟩ := eventually_atTop.1 ((tendsto_order.1 hdec').2 η hη)
  let A := max P (max 1 (2*(H+Real.log 2+1)))
  have hA : 1 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAH : 2*(H+Real.log 2+1) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  let Z := earlyPulse μ A
  have hder (t : ℝ) := earlyPulse_sol hμ A t
  have htail (t : ℝ) : frozenTailEnergy μ 2 (Z t) = 0 := earlyPulse_tail_zero μ A t
  have htail1 (t : ℝ) : frozenTailEnergy μ 1 (Z t) = (Z t 1)^2 := by
    rw [frozenTailEnergy_peel hμ.le hμ1 1,htail t,mul_zero,add_zero]
  have hz1 (t : ℝ) : Z t 1 < 0 := by
    change earlyPulse μ A t 1 < 0
    rw [earlyPulse_apply_one hμ]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (zero_lt_one.trans_le hA) hr))
      (div_pos zero_lt_one (Real.cosh_pos _))
  have hangle (t : ℝ) : (Z t 1)^2/frozenTailEnergy μ 1 (Z t) = 1 := by
    rw [htail1 t,div_self (pow_ne_zero _ (hz1 t).ne)]
  have hdriver (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : A/2 ≤ -(Z t 0) := by
    have hx : A*(t-2) ≤ -1 := by
      have hh := mul_le_mul_of_nonneg_left (show t-2 ≤ -1 by linarith [ht.2])
        (zero_le_one.trans hA)
      linarith only [hh,hA]
    change A/2 ≤ -(earlyPulse μ A t 0)
    rw [earlyPulse_apply_zero hμ,←mul_neg,←neg_div]
    have hh := mul_le_mul_of_nonneg_left (sinh_cosh_neg_bound hx) (zero_le_one.trans hA)
    linarith only [hh]
  have hG (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : properConeTail μ 2 Z t 1 ≤ η := by
    have hx : A*(t-2) ≤ -A := by
      have hh := mul_le_mul_of_nonneg_left (show t-2 ≤ -1 by linarith [ht.2])
        (zero_le_one.trans hA)
      linarith only [hh]
    have hcosh : Real.exp A/2 ≤ Real.cosh (A*(t-2)) := by
      rw [Real.cosh_eq]
      have he := Real.exp_le_exp.mpr (show A ≤ -(A*(t-2)) by linarith only [hx])
      linarith [Real.exp_pos (A*(t-2))]
    have hq : 1/Real.cosh (A*(t-2)) ≤ 2*Real.exp (-A) := by
      apply (div_le_iff₀ (Real.cosh_pos _)).2
      have hh := mul_le_mul_of_nonneg_left hcosh (show 0 ≤ 2*Real.exp (-A) by positivity)
      have heq : 2*Real.exp (-A)*(Real.exp A/2) = 1 := by
        calc
          _ = Real.exp (-A)*Real.exp A := by ring
          _ = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
      rwa [heq] at hh
    have hqq := pow_le_pow_left₀ (div_nonneg zero_le_one (Real.cosh_pos _).le) hq 2
    have htime : (2-t)^2 ≤ 4 := by nlinarith [ht.1,ht.2]
    have hscale : (A/Real.sqrt μ)^2 = A^2/μ := by rw [div_pow,Real.sq_sqrt hμ.le]
    have hexp : (2*Real.exp (-A))^2 ≤ 4*Real.exp (-A) := by
      have he : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hA])
      have h := mul_le_of_le_one_left (Real.exp_pos (-A)).le he
      nlinarith only [h]
    unfold properConeTail
    rw [htail1,show Z t 1 = -(A/Real.sqrt μ)*(1/Real.cosh (A*(t-2))) from earlyPulse_apply_one hμ A t,
      mul_pow,neg_sq,hscale]
    calc
      _ ≤ 4*((A^2/μ)*(4*Real.exp (-A))) :=
        mul_le_mul htime (mul_le_mul_of_nonneg_left (hqq.trans hexp) (by positivity))
          (by positivity) (by norm_num)
      _ = (16/μ)*(A^2*Real.exp (-A)) := by ring
      _ ≤ η := (hP A (le_max_left _ _)).le
  have hdose (t : ℝ) : effectiveSuffixDose μ Z 0 t = -(Z t 0) := by
    unfold effectiveSuffixDose
    rw [hangle, mul_one]
  have hc : Continuous (fun t => -(Z t 0)) :=
    ((coord 0).continuous.comp (continuous_iff_continuousAt.2 (fun t => (hder t).continuousAt))).neg
  have hInt : A/2 ≤ ∫ t in (0:ℝ)..1, effectiveSuffixDose μ Z 0 t := by
    simp only [hdose]
    have hh := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (0:ℝ) ≤ 1) (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) hdriver
    simpa using hh
  have hi : ContinuousOn (fun t : ℝ => 1/((2:ℝ)-t)) (Icc (0:ℝ) 1) :=
    continuousOn_const.div (continuous_const.sub continuous_id).continuousOn (fun t ht =>
      (sub_pos.mpr (ht.2.trans_lt (by norm_num))).ne')
  have hf : IntervalIntegrable (fun t => effectiveSuffixDose μ Z 0 t) volume 0 1 := by
    simpa only [hdose] using hc.intervalIntegrable 0 1
  refine ⟨Z,hder,fun t ht => ⟨hz1 t,hG t ht,by simp [properConeTail,htail],hangle t⟩,?_⟩
  rw [intervalIntegral.integral_sub hf (hi.intervalIntegrable_of_Icc (by norm_num)),
    integral_inv_remaining (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)]
  norm_num at *
  linarith only [hAH,hInt]

end Obukhov
