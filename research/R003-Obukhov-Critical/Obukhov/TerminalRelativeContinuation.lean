import Obukhov.TerminalTrace
import Obukhov.RelativePhysicalEnergy
import Obukhov.TerminalGlue
import Obukhov.ExposureSummability

/-! An all-sign continuation principle from a critical terminal datum
and strong convergence in physical energy. -/

open Set Filter
open scoped Topology InnerProductSpace

noncomputable section

namespace Obukhov

private lemma physicalSq_continuous {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    Continuous (physicalSq μ hμ hμ1) :=
  (wmul (physicalWeight μ) (abs_physicalWeight_le_one hμ hμ1)).continuous.inner continuous_id

/-- If the preterminal data converge strongly in the physical norm to a
critical datum, backward relative-energy uniqueness bounds the critical
norm near the endpoint. No sign assumption is used. -/
theorem extend_of_terminal_physical_convergence {μ T : ℝ} (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hT : 0 < T) {X : ℝ → L2}
    (hX : IsPreterminalSolution μ T X) (z : L2)
    (hStrong : Tendsto (fun t => physicalSq μ hμ.le hμ1 (X t-z))
      (𝓝[<] T) (𝓝 0)) :
    ∃ S > T, ∃ U : ℝ → L2, EqOn U X (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t := by
  obtain ⟨d,hd,Y,hY0,hY⟩ := terminal_local_solution_left hμ.le hμ1 T z
  let s : ℝ := max 0 (T-d)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hsT : s < T := max_lt hT (by linarith)
  have hsub : Icc s T ⊆ Icc (T-d) T := Icc_subset_Icc (le_max_right _ _) le_rfl
  have hYc : ContinuousOn Y (Icc s T) := fun t ht =>
    ((hY t (hsub ht)).mono hsub).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM T ⟨hsT.le,le_rfl⟩)
  have hYt : Tendsto (fun t => Y t) (𝓝[<] T) (𝓝 z) := by
    have hh := (hYc T ⟨hsT.le,le_rfl⟩).mono (Ico_subset_Icc_self : Ico s T ⊆ Icc s T)
    rw [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT hsT, hY0] at hh
    exact hh
  have hYlim : Tendsto (fun t => physicalSq μ hμ.le hμ1 (Y t-z)) (𝓝[<] T) (𝓝 0) := by
    have h0 : physicalSq μ hμ.le hμ1 (0:L2) = 0 := by simp [physicalSq_eq_tsum]
    have hy := hYt.sub (tendsto_const_nhds (x := z))
    rw [sub_self] at hy
    simpa only [Function.comp_def,h0] using
      (physicalSq_continuous hμ.le hμ1).continuousAt.tendsto.comp hy
  let W := fun t => physicalSq μ hμ.le hμ1 (X t-Y t)
  have hW0 (t : ℝ) : 0 ≤ W t := physicalSq_nonneg hμ.le hμ1 _
  have hWle (t : ℝ) : W t ≤ 2*(physicalSq μ hμ.le hμ1 (X t-z)+
      physicalSq μ hμ.le hμ1 (Y t-z)) := by
    unfold W
    rw [show X t-Y t = (X t-z) + -(Y t-z) by abel]
    exact (physicalSq_add_le hμ.le hμ1 _ _).trans_eq
      (by rw [physicalSq_neg])
  have hWlim : Tendsto W (𝓝[<] T) (𝓝 0) := by
    refine squeeze_zero hW0 hWle ?_
    simpa using (hStrong.add hYlim).const_mul 2
  have hDaux (t : ℝ) : ∃ D : ℝ, t ∈ Ico s T →
      HasDerivWithinAt W D (Ico s T) t ∧ -(6*M)*W t ≤ D := by
    by_cases ht : t ∈ Ico s T
    · have hXt := (hX t ⟨hs0.trans ht.1,ht.2⟩).mono
        (show Ico s T ⊆ Ico 0 T from fun _ hu => ⟨hs0.trans hu.1, hu.2⟩)
      have hYt' := (hY t (hsub ⟨ht.1,ht.2.le⟩)).mono
        (show Ico s T ⊆ Icc (T-d) T from fun _ hu => hsub ⟨hu.1,hu.2.le⟩)
      obtain ⟨D,hD,habs⟩ := relative_physical_deriv hμ.le hμ1 hM0 hXt hYt'
        (fun k => (abs_apply_le _ _).trans (hM t ⟨ht.1,ht.2.le⟩))
      refine ⟨D,fun _ => ⟨hD,?_⟩⟩
      have hneg := (neg_le_abs D).trans habs
      change -(6*M)*physicalSq μ hμ.le hμ1 (X t-Y t) ≤ D
      linarith
    · exact ⟨0,fun hu => (ht hu).elim⟩
  choose D hD using hDaux
  have hzero := terminal_backward_gronwall (fun t ht => (hD t ht).1)
    (fun t _ => hW0 t) (fun t ht => (hD t ht).2) hWlim
  have huniq (t : ℝ) (ht : t ∈ Ico s T) : X t = Y t :=
    sub_eq_zero.mp (eq_zero_of_physicalSq_eq_zero hμ hμ1 (hzero t ht))
  have hXearly : ContinuousOn X (Icc 0 s) := fun t ht =>
    ((hX t ⟨ht.1,ht.2.trans_lt hsT⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hsT⟩)).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hXearly
  refine extend_of_preterminal_norm_bound hμ.le hμ1 hT hX (M := max B M) ?_
  intro t ht
  by_cases hs' : s ≤ t
  · rw [huniq t ⟨hs',ht.2⟩]
    exact (hM t ⟨hs',ht.2.le⟩).trans (le_max_right _ _)
  · exact (hB t ⟨ht.1,(not_le.mp hs').le⟩).trans (le_max_left _ _)


/-- A critical coordinate trace carrying the full physical energy permits
continuation. The statement uses only scalar limits and one energy identity. -/
theorem extend_of_terminal_trace_no_defect {μ T : ℝ} (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hT : 0 < T) {X : ℝ → L2}
    (hX : IsPreterminalSolution μ T X) (z : L2)
    (hCoord : ∀ k, Tendsto (fun t => X t k) (𝓝[Ico 0 T] T) (𝓝 (z k)))
    (hEnergy : physicalSq μ hμ.le hμ1 z = physicalSq μ hμ.le hμ1 (X 0)) :
    ∃ S > T, ∃ U : ℝ → L2, EqOn U X (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t := by
  have hc (k : ℕ) : Tendsto (fun t => terminalPhysicalScale μ hμ1 (X t) k)
      (𝓝[Ico 0 T] T) (𝓝 (terminalPhysicalScale μ hμ1 z k)) := by
    simpa only [terminalPhysicalScale_apply] using (hCoord k).const_mul ((Real.sqrt μ)^k)
  have hnorm : ‖terminalPhysicalScale μ hμ1 z‖ = ‖terminalPhysicalScale μ hμ1 (X 0)‖ := by
    have hq : ‖terminalPhysicalScale μ hμ1 z‖^2 =
        ‖terminalPhysicalScale μ hμ1 (X 0)‖^2 := by
      simpa only [terminalPhysicalScale_sq hμ.le,physicalSq_eq_tsum] using hEnergy
    nlinarith [norm_nonneg (terminalPhysicalScale μ hμ1 z),
      norm_nonneg (terminalPhysicalScale μ hμ1 (X 0))]
  have hLim := (terminal_physical_tendsto_iff_no_defect hμ.le hμ1 hT hX hc).2 hnorm
  rw [nhdsWithin_Ico_eq_nhdsLT hT] at hLim
  have hDiff : Tendsto (fun t => terminalPhysicalScale μ hμ1 (X t-z)) (𝓝[<] T) (𝓝 0) := by
    simpa only [map_sub, sub_self] using
      hLim.sub (tendsto_const_nhds (x := terminalPhysicalScale μ hμ1 z))
  apply extend_of_terminal_physical_convergence hμ hμ1 hT hX z
  simpa only [terminalPhysicalScale_sq hμ.le,physicalSq_eq_tsum,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    using hDiff.norm.pow 2

end Obukhov
