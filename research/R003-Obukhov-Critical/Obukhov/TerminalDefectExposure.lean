import Obukhov.TerminalDefectFlux
import Obukhov.TerminalLateExposure

/-! Positive physical defect forces linear exposure even after any fixed
proper time, at every sufficiently remote shell. -/
open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

/-- An upper bound on one shell's late exposure caps any physical defect
by the physical tail at a proper time times the amplification factor. -/
theorem physical_defect_le_of_late_exposure_cap {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) {s : ℝ} (hs : s ∈ Ico 0 T)
    (m : ℕ) (C : ℝ)
    (hC : ∀ t ∈ Ico s T, (∫ u in s..t, negPart (Z u) m) ≤ C) :
    ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 - ‖W‖^2 ≤
      (μ^(m+1)*frozenTailEnergy μ (m+1) (Z s))*Real.exp (2*C) := by
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have htail := terminal_physical_tail_limit hμ0.le hμ1 hZ hW m
  have hmem : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico s T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ← nhdsWithin_Ico_eq_nhdsLT hs.2]
    exact eventually_mem_nhdsWithin
  have hb : ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 -
      (∑ k ∈ Finset.range (m+1), (W k)^2) ≤
      (μ^(m+1)*frozenTailEnergy μ (m+1) (Z s))*Real.exp (2*C) := by
    apply le_of_tendsto htail
    apply hmem.mono
    intro t ht
    have hh := frozenTailEnergy_le_late_exposure hμ0.le hμ1 hZ hs.1 ht.1 ht.2 m
    have hn : 0 ≤ frozenTailEnergy μ (m+1) (Z s) :=
      tsum_nonneg (fun _ => by positivity)
    have he := Real.exp_le_exp.mpr (show 2*(∫ u in s..t, negPart (Z u) m) ≤ 2*C by
      linarith [hC t ht])
    exact (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left he hn))
      (pow_nonneg hμ0.le (m+1))).trans_eq (by ac_rfl)
  have hQ : (∑ k ∈ Finset.range (m+1), (W k)^2) ≤ ‖W‖^2 := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq W).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  linarith

/-- A cofinal set of shells satisfying the critical linear late-exposure
cap already rules out physical energy loss. The sharp cancellation at
the coefficient uses the vanishing critical tail at the fixed proper time. -/
theorem terminal_no_defect_of_cofinal_critical_late_exposure {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) {s : ℝ} (hs : s ∈ Ico 0 T)
    (B : ℝ)
    (hC : ∃ᶠ m : ℕ in atTop, ∀ t ∈ Ico s T,
      (∫ u in s..t, negPart (Z u) m) ≤ ((m+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B) :
    ‖W‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖ := by
  let g := fun m : ℕ => ∑' k : ℕ, (Z s (m+1+k))^2
  have hg : Tendsto g atTop (𝓝 0) := by
    have hh := (summable_sq (Z s)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, (Z s k)^2)).sub hh
    rw [sub_self] at hsub
    refine hsub.congr' (Eventually.of_forall fun m => ?_)
    have he := (summable_sq (Z s)).sum_add_tsum_nat_add (m+1)
    change (∑ k ∈ Finset.range (m+1), (Z s k)^2) + (∑' k : ℕ, (Z s (k+(m+1)))^2) =
      ∑' k : ℕ, (Z s k)^2 at he
    have hgg : g m = ∑' k : ℕ, (Z s (k+(m+1)))^2 := by simp only [g, Nat.add_comm]
    change (∑' k : ℕ, (Z s k)^2) - (∑ k ∈ Finset.range (m+1), (Z s k)^2) = g m
    rw [hgg]
    exact sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm _ _))
  have hD : ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 - ‖W‖^2 ≤ 0 := by
    have hh : Tendsto (fun m => g m * Real.exp (2*B)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hg.mul_const (Real.exp (2*B))
    apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hh
    apply hC.mono
    intro m hm
    have h := physical_defect_le_of_late_exposure_cap hμ0 hμ1 hT hZ hW hs m
      (((m+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B) hm
    have hExp :
        μ^(m+1)*Real.exp (2*(((m+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B)) =
          Real.exp (2*B) := by
      have hex : μ^(m+1) = Real.exp (((m+1 : ℕ) : ℝ)*Real.log μ) := by
        rw [Real.exp_nat_mul,Real.exp_log hμ0]
      rw [hex, ← Real.exp_add]
      congr 1
      ring
    have he : μ^(m+1)*frozenTailEnergy μ (m+1) (Z s) *
        Real.exp (2*(((m+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B)) =
          frozenTailEnergy μ (m+1) (Z s)*Real.exp (2*B) := by
      calc
        _ = frozenTailEnergy μ (m+1) (Z s) *
              (μ^(m+1)*Real.exp (2*(((m+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B))) := by ac_rfl
        _ = _ := by rw [hExp]
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (frozenTailEnergy_le_critical_tail hμ0.le hμ1 _ _) (Real.exp_nonneg _))
  have hWle : ‖W‖ ≤ ‖terminalPhysicalScale μ hμ1 (Z 0)‖ := by
    haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
    exact lp.norm_le_of_tendsto
      ((eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)).mono (fun _ ht =>
        (terminalPhysicalScale_norm_conserved hμ0.le hμ1 hZ ht).le))
      (tendsto_pi_nhds.2 hW)
  nlinarith [norm_nonneg W, norm_nonneg (terminalPhysicalScale μ hμ1 (Z 0))]

/-- A positive physical defect forces every sufficiently remote shell to
exceed the critical linear late-exposure scale by any prescribed constant,
even when the exposure is counted only after a fixed proper time. -/
theorem eventually_late_exposure_gt_of_physical_defect {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) {s : ℝ} (hs : s ∈ Ico 0 T)
    (hdef : ‖W‖ < ‖terminalPhysicalScale μ hμ1 (Z 0)‖) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∃ t ∈ Ico s T,
      ((m+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B < ∫ u in s..t, negPart (Z u) m := by
  by_contra h
  have hh : ∃ᶠ m : ℕ in atTop, ∀ t ∈ Ico s T,
      (∫ u in s..t, negPart (Z u) m) ≤ ((m+1 : ℕ) : ℝ)*(-Real.log μ)/2+B := by
    intro hgood
    apply h
    exact hgood.mono fun m hm => by
      by_contra hbad
      apply hm
      intro t ht
      exact le_of_not_gt (fun hv => hbad ⟨t,ht,hv⟩)
  exact hdef.ne (terminal_no_defect_of_cofinal_critical_late_exposure hμ0 hμ1 hT hZ hW hs B hh)

end Obukhov
