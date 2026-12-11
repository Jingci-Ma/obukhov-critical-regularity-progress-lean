import Obukhov.MacroscopicFrontPersistence

open Filter Set
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

/-- A positive physical defect forces a first macroscopic level crossing in
every sufficiently remote physical suffix. -/
theorem eventually_physical_suffix_first_hit {μ T level : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (h0 : 0 < level)
    (hlevel : level < ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 - ‖W‖^2) :
    ∀ᶠ k : ℕ in atTop, ∃ s ∈ Ioo 0 T,
      μ^(k+3)*frozenTailEnergy μ (k+3) (Z s) = level ∧
      ∀ t ∈ Ico 0 s, μ^(k+3)*frozenTailEnergy μ (k+3) (Z t) < level := by
  let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
  let B (k : ℕ) (t : ℝ) := μ^(k+3)*frozenTailEnergy μ (k+3) (Z t)
  let P := terminalPhysicalScale μ hμ1 (Z 0)
  have he (j : ℕ) : (P j)^2 = μ^j*(Z 0 j)^2 := by
    change (terminalPhysicalScale μ hμ1 (Z 0) j)^2 = _
    rw [terminalPhysicalScale_apply, mul_pow, ←pow_mul, Nat.mul_comm j 2,
      pow_mul, Real.sq_sqrt hμ0.le]
  have hlim : Tendsto (fun k => B k 0) atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (k+3), μ^j*(Z 0 j)^2) atTop (𝓝 (M^2)) := by
      change Tendsto _ atTop (𝓝 (‖P‖^2))
      rw [norm_sq_eq_tsum]
      simp only [← he]
      exact (summable_sq P).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
    have h := (tendsto_const_nhds (x := M^2)).sub hp
    rw [sub_self] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    exact (frozenTailEnergy_physical_remainder hμ0.le hμ1 (k+3) (Z 0)).symm
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  apply (hlim.eventually (Iio_mem_nhds h0)).mono
  intro k hk
  have hk' : B k 0 < level := hk
  have hQ : (∑ j ∈ Finset.range (k+3), (W j)^2) ≤ ‖W‖^2 := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq W).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hL := terminal_physical_tail_limit hμ0.le hμ1 hZ hW (k+2)
  have hlate : ∀ᶠ t in 𝓝[Ico 0 T] T, level < B k t :=
    hL.eventually (Ioi_mem_nhds (hlevel.trans_le (sub_le_sub_left hQ _)))
  obtain ⟨b,hb,hbL⟩ := ((eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)).and hlate).exists
  have hc : ContinuousOn (B k) (Icc 0 b) := by
    have hz : ContinuousOn Z (Icc 0 b) := fun t ht => ((hZ t ⟨ht.1,ht.2.trans_lt hb.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hb.2⟩)).continuousWithinAt
    have he' (t : ℝ) : B k t = ‖terminalPhysicalScale μ hμ1 (Z t)‖^2 -
        ∑ j ∈ Finset.range (k+3), μ^j*(Z t j)^2 :=
      frozenTailEnergy_physical_remainder hμ0.le hμ1 (k+3) (Z t)
    rw [show B k = (fun t => ‖terminalPhysicalScale μ hμ1 (Z t)‖^2 -
      ∑ j ∈ Finset.range (k+3), μ^j*(Z t j)^2) from funext he']
    exact ((continuous_norm.comp_continuousOn ((terminalPhysicalScale μ hμ1).continuous.comp_continuousOn hz)).pow 2).sub
      (continuousOn_finset_sum _ (fun j _ => continuousOn_const.mul
        (((coord j).continuous.comp_continuousOn hz).pow 2)))
  let K := Icc 0 b ∩ (B k) ⁻¹' ({level} : Set ℝ)
  have hK0 : K.Nonempty := (intermediate_value_Icc hb.1 hc) ⟨hk'.le,hbL.le⟩
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s,hs,hmin⟩ := hKc.exists_isLeast hK0
  have hsEq : B k s = level := hs.2
  have hs0 : 0 < s := by
    by_contra! hs'
    have heq : s = 0 := le_antisymm hs' hs.1.1
    rw [heq] at hsEq
    exact hk'.ne hsEq
  refine ⟨s, ⟨hs0,hs.1.2.trans_lt hb.2⟩,hsEq,fun t ht => ?_⟩
  by_contra! ht'
  have htc : ContinuousOn (B k) (Icc 0 t) := hc.mono
    (Icc_subset_Icc_right (ht.2.le.trans hs.1.2))
  obtain ⟨q,hq,hqe⟩ := (intermediate_value_Icc ht.1 htc) ⟨hk'.le,ht'⟩
  have hqK : q ∈ K := ⟨⟨hq.1,hq.2.trans (ht.2.le.trans hs.1.2)⟩,hqe⟩
  exact (not_lt_of_ge (hmin hqK)) (hq.2.trans_lt ht.2)

end Obukhov
