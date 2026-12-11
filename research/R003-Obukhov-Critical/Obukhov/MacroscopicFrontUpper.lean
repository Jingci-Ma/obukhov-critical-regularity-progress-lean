import Obukhov.MacroscopicFrontPersistence
import Obukhov.PhysicalSuffixOccupation

open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

/-- Once a physical suffix reaches a level below a putative nonzero
defect, its remaining duration is at most a geometric physical time.
Together with the flux capacity lower bound this pins down the physical
front's clock, not the preceding subphysical exposure. -/
theorem physical_defect_remaining_time_upper {μ T level : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (h0 : 0 ≤ level)
    (hlevel : level ≤ ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2)
    {s : ℝ} (hs : s ∈ Ico 0 T) (k : ℕ)
    (hslevel : level ≤ μ^(k+3)*frozenTailEnergy μ (k+3) (Z s))
    {a : ℝ} (ha0 : 0 < a) (har : Real.sqrt μ < a^2) (ha1 : a^2 < 1) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
    r*(T-s)*level^2 ≤ 2*r^(k+3)*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹ := by
  intro r M
  let B := fun t => μ^(k+3)*frozenTailEnergy μ (k+3) (Z t)
  let C := 2*r^(k+3)*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹
  have hr : 0 ≤ r := Real.sqrt_nonneg μ
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hmem : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico s T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ← nhdsWithin_Ico_eq_nhdsLT hs.2]
    exact eventually_mem_nhdsWithin
  have hp := physical_suffix_persists_above_level hμ0 hμ1.le hT hZ hW hlevel hs k hslevel
  have hg : Tendsto (fun t => r*(t-s)*level^2) (𝓝[Ico 0 T] T) (𝓝 (r*(T-s)*level^2)) :=
    (((tendsto_id'.2 nhdsWithin_le_nhds).sub_const s).const_mul r).mul_const _
  change r*(T-s)*level^2 ≤ C
  apply le_of_tendsto hg
  apply hmem.mono
  intro t ht
  have ht' : t ∈ Ico 0 T := ⟨hs.1.trans ht.1,ht.2⟩
  have hoc : r*(∫ u in 0..t, (B u)^2) ≤ C :=
    physical_suffix_sq_occupation hμ0.le hμ1.le hZ ht' k ha0 har ha1
  have hzc : ContinuousOn Z (Icc 0 t) := fun u hu => ((hZ u ⟨hu.1,hu.2.trans_lt ht.2⟩).mono
    (fun _ hv => ⟨hv.1,hv.2.trans_lt ht.2⟩)).continuousWithinAt
  have hBs : ContinuousOn B (Icc 0 t) := by
    have hB (u : ℝ) : B u = ‖terminalPhysicalScale μ hμ1.le (Z u)‖^2 -
        ∑ j ∈ Finset.range (k+3), μ^j*(Z u j)^2 :=
      frozenTailEnergy_physical_remainder hμ0.le hμ1.le (k+3) (Z u)
    rw [show B = (fun t => ‖terminalPhysicalScale μ hμ1.le (Z t)‖^2 -
      ∑ j ∈ Finset.range (k+3), μ^j*(Z t j)^2) from funext hB]
    exact ((continuous_norm.comp_continuousOn ((terminalPhysicalScale μ hμ1.le).continuous.comp_continuousOn hzc)).pow 2).sub
      (continuousOn_finset_sum _ (fun j _ => continuousOn_const.mul
        (((coord j).continuous.comp_continuousOn hzc).pow 2)))
  have hpoly : ContinuousOn (fun u => (B u)^2) (Icc 0 t) := hBs.pow 2
  have h01 : IntervalIntegrable (fun u => (B u)^2) volume 0 s :=
    (hpoly.mono (Icc_subset_Icc_right ht.1)).intervalIntegrable_of_Icc hs.1
  have h12 : IntervalIntegrable (fun u => (B u)^2) volume s t :=
    (hpoly.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc ht.1
  have hsum := intervalIntegral.integral_add_adjacent_intervals h01 h12
  have h01nonneg : 0 ≤ ∫ u in 0..s, (B u)^2 :=
    intervalIntegral.integral_nonneg hs.1 (fun _ _ => sq_nonneg _)
  have hm := intervalIntegral.integral_mono_on ht.1
    (continuous_const.intervalIntegrable s t : IntervalIntegrable (fun _ => level^2) volume s t) h12
    (fun u (hu : u ∈ Icc s t) => pow_le_pow_left₀ h0
      (hp u ⟨hu.1,hu.2.trans_lt ht.2⟩) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have : (t-s)*level^2 ≤ ∫ u in 0..t, (B u)^2 := by linarith only [hm,hsum,h01nonneg]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left this hr).trans hoc

end Obukhov
