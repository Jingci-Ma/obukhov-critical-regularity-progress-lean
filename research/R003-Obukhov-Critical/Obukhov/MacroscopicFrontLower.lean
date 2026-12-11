import Obukhov.PhysicalSaturation
import Obukhov.TerminalDefectFlux

open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

/-- Physical flux capacity gives a lower bound on the time left to move
a fixed positive fraction of energy through a high shell. -/
theorem physical_defect_remaining_time_lower {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) {s : ℝ} (hs : s ∈ Ico 0 T) (k : ℕ) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    let D := M^2 - ‖W‖^2
    r^k*(D - μ^(k+1)*frozenTailEnergy μ (k+1) (Z s)) ≤ 2*M^3*(T-s) := by
  intro r M D
  let B := fun t => μ^(k+1)*frozenTailEnergy μ (k+1) (Z t)
  let Q := ∑ j ∈ Finset.range (k+1), (W j)^2
  have hr : 0 ≤ r := Real.sqrt_nonneg μ
  have hR : 0 ≤ r^k := pow_nonneg hr _
  have hM : 0 ≤ M := norm_nonneg _
  have hB : Tendsto B (𝓝[Ico 0 T] T) (𝓝 (M^2-Q)) :=
    terminal_physical_tail_limit hμ0.le hμ1 hZ hW k
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hfilter : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico s T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ← nhdsWithin_Ico_eq_nhdsLT hs.2]
    exact eventually_mem_nhdsWithin
  have hfix (j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 T) : |r^j*Z t j| ≤ M := by
    simpa only [M,terminalPhysicalScale_apply,
      terminalPhysicalScale_norm_conserved hμ0.le hμ1 hZ ht] using
      abs_apply_le (terminalPhysicalScale μ hμ1 (Z t)) j
  have hp (t : ℝ) (ht : t ∈ Ico s T) : r^k*(B t-B s) ≤ 2*M^3*(t-s) := by
    have hc : ContinuousOn Z (Icc s t) := fun u hu => ((hZ u
      ⟨hs.1.trans hu.1,hu.2.trans_lt ht.2⟩).mono
      (fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt ht.2⟩)).continuousWithinAt
    let f := fun u => r^k*(2*(-Z u k)*((r^(k+1))*Z u (k+1))^2)
    have hf : ContinuousOn f (Icc s t) :=
      continuousOn_const.mul ((continuousOn_const.mul ((coord k).continuous.comp_continuousOn hc).neg).mul
        ((continuousOn_const.mul ((coord (k+1)).continuous.comp_continuousOn hc)).pow 2))
    have hh := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hf.intervalIntegrable_of_Icc ht.1) (continuous_const.intervalIntegrable s t)
      (g := fun _ => 2*M^3) (fun u hu => by
        have hu' : u ∈ Ico 0 T := ⟨hs.1.trans hu.1,hu.2.trans_lt ht.2⟩
        have h1 : -Z u k * r^k ≤ M := by
          have h := (neg_le_abs (r^k*Z u k)).trans (hfix k u hu')
          convert h using 1; ring
        have h2 : (r^(k+1)*Z u (k+1))^2 ≤ M^2 := by
          rw [←sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfix (k+1) u hu') 2
        have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (r^(k+1)*Z u (k+1)))
        have h4 := mul_le_mul_of_nonneg_left h2 hM
        dsimp [f]
        nlinarith only [h3,h4])
    unfold f at hh
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hh
    have h := physical_suffix_flux_identity hμ0.le hμ1 hZ hs.1 ht.1 ht.2 k
    change B t-B s = _ at h
    rw [← h] at hh
    simpa only [mul_comm (t-s)] using hh
  have hfL := (hB.sub_const (B s)).const_mul (r^k)
  have hfR : Tendsto (fun t => 2*M^3*(t-s)) (𝓝[Ico 0 T] T) (𝓝 (2*M^3*(T-s))) :=
    ((tendsto_id'.2 nhdsWithin_le_nhds).sub_const s).const_mul (2*M^3)
  have hh := le_of_tendsto_of_tendsto hfL hfR (hfilter.mono hp)
  have hQ : Q ≤ ‖W‖^2 := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq W).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  change r^k*(D-B s) ≤ _
  exact (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith only [hQ]) hR).trans hh

end Obukhov
