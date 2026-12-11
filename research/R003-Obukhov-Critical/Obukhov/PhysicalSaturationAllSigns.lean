import Obukhov.PhysicalSaturation
import Obukhov.TerminalGlue

/-! Reversibility yields a physical quartic occupation bound for both signs. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

set_option maxHeartbeats 600000

theorem physical_positive_l4_occupation {μ T S : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hS : S ∈ Ico 0 T) (k : ℕ) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    r * (∫ t in 0..S, (r^(k+3)*max (Z t (k+3)) 0)^4) ≤
      r^(k+3)*M^3*(5+r) := by
  intro r M
  by_cases h0 : S = 0
  · simp only [h0,intervalIntegral.integral_same,mul_zero]
    positivity
  have hSp : 0 < S := lt_of_le_of_ne hS.1 (Ne.symm h0)
  let Y := fun t => -Z (S-t)
  have hmaps : MapsTo (fun t : ℝ => S-t) (Ico 0 S) (Ico 0 T) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2.le,(sub_le_self S ht.1).trans_lt hS.2⟩
  have hY : IsPreterminalSolution μ S Y := by
    intro t ht
    have hs := (hasDerivWithinAt_id t (Ico 0 S)).const_sub S
    have hd := ((hZ (S-t) (hmaps ht)).scomp t hs hmaps).neg
    simpa [Y,Function.comp_def, F_neg_state] using hd
  have hM : ‖terminalPhysicalScale μ hμ1 (Y 0)‖ = M := by
    simp only [Y,sub_zero,map_neg,norm_neg,M]
    exact terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ hS
  let p := fun t => (r^(k+3)*max (Z t (k+3)) 0)^4
  let G := fun a => r*(∫ t in a..S, p t)
  let C := r^(k+3)*M^3*(5+r)
  have hbound (a : ℝ) (ha : a ∈ Ioo 0 S) : G a ≤ C := by
    have ha' : S-a ∈ Ico 0 S := ⟨sub_nonneg.mpr ha.2.le, sub_lt_self _ ha.1⟩
    have hh := physical_negative_l4_occupation hμ0 hμ1 hY ha' k
    change r*(∫ t in 0..S-a, (r^(k+3)*negPart (Y t) (k+3))^4) ≤
      r^(k+3)*‖terminalPhysicalScale μ hμ1 (Y 0)‖^3*(5+r) at hh
    have hInt : (∫ t in 0..S-a, (r^(k+3)*negPart (Y t) (k+3))^4) =
        ∫ t in a..S,p t := by
      simpa only [p,negPart,Y,lp.coeFn_neg,Pi.neg_apply,neg_neg,sub_sub_cancel,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (f := p) (a := (0 : ℝ)) (b := S-a) S)
    rw [hM,hInt] at hh
    exact hh
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht => ((hZ t ⟨ht.1,ht.2.trans_lt hS.2⟩).mono
    (fun _ hu => ⟨hu.1,hu.2.trans_lt hS.2⟩)).continuousWithinAt
  have hc' := (coord (k+3)).continuous.comp_continuousOn hc
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hp : ContinuousOn p (Icc 0 S) :=
    (continuousOn_const.mul (hm.comp_continuousOn (hc'.prodMk continuousOn_const))).pow 4
  have hG : ContinuousOn G (Icc 0 S) := by
    have hi : IntegrableOn p (uIcc 0 S) volume := by
      rw [uIcc_of_le hS.1, ← intervalIntegrable_iff_integrableOn_Icc_of_le hS.1]
      exact hp.intervalIntegrable_of_Icc hS.1
    have h := intervalIntegral.continuousOn_primitive_interval_left hi
    rw [uIcc_of_le hS.1] at h
    exact continuousOn_const.mul h
  change G 0 ≤ C
  have hm0 : (0 : ℝ) ∈ closure (Ioo 0 S) := by
    rw [closure_Ioo hSp.ne]
    exact left_mem_Icc.mpr hS.1
  exact ContinuousWithinAt.closure_le hm0
    ((hG 0 (left_mem_Icc.mpr hS.1)).mono Ioo_subset_Icc_self) continuousWithinAt_const hbound

/-- Quartic occupation of the full physical amplitude on a proper interval. -/
theorem physical_l4_occupation {μ T S : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hS : S ∈ Ico 0 T) (k : ℕ) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    r * (∫ t in 0..S, (r^(k+3)*Z t (k+3))^4) ≤ 2*r^(k+3)*M^3*(5+r) := by
  intro r M
  have hp := physical_positive_l4_occupation hμ0 hμ1 hZ hS k
  have hn := physical_negative_l4_occupation hμ0 hμ1 hZ hS k
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht => ((hZ t ⟨ht.1,ht.2.trans_lt hS.2⟩).mono
    (fun _ hu => ⟨hu.1,hu.2.trans_lt hS.2⟩)).continuousWithinAt
  have hc' := (coord (k+3)).continuous.comp_continuousOn hc
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have H (t : ℝ) : (r^(k+3)*Z t (k+3))^4 =
      (r^(k+3)*max (Z t (k+3)) 0)^4 + (r^(k+3)*negPart (Z t) (k+3))^4 := by
    by_cases ht : 0 ≤ Z t (k+3)
    · simp [negPart,max_eq_left ht,max_eq_right (neg_nonpos.mpr ht)]
    · simp only [negPart,max_eq_right (le_of_not_ge ht),max_eq_left (neg_nonneg.mpr (le_of_not_ge ht)),
        mul_zero,zero_pow (by omega : 4 ≠ 0),zero_add]
      ring
  have hi₁ : IntervalIntegrable (fun t => (r^(k+3)*max (Z t (k+3)) 0)^4) volume 0 S := by
    have hh : ContinuousOn (fun t => (r^(k+3)*max (Z t (k+3)) 0)^4) (Icc 0 S) :=
      (continuousOn_const.mul (hm.comp_continuousOn (hc'.prodMk continuousOn_const))).pow 4
    exact hh.intervalIntegrable_of_Icc hS.1
  have hi₂ : IntervalIntegrable (fun t => (r^(k+3)*negPart (Z t) (k+3))^4) volume 0 S := by
    have hh : ContinuousOn (fun t => (r^(k+3)*negPart (Z t) (k+3))^4) (Icc 0 S) :=
      (continuousOn_const.mul (hm.comp_continuousOn (hc'.neg.prodMk continuousOn_const))).pow 4
    exact hh.intervalIntegrable_of_Icc hS.1
  simp_rw [H]
  rw [intervalIntegral.integral_add hi₁ hi₂]
  dsimp [r,M] at *
  linarith only [hp,hn]
end Obukhov
