import Obukhov.PreheatingBarrier

/-! If the far-ahead tail is cold, all of the necessary downstream
preheating must be in the immediate successor of a nonnegative shell. -/

open Set

noncomputable section

namespace Obukhov

/-- Behind a nonnegative boundary, a cold tail after its immediate successor
forces that successor itself to achieve the inverse-time amplitude at any
putative finite terminal time. -/
theorem one_le_remaining_mul_immediate_preheating {μ T s ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ B)
    (hs : s ∈ Ico 0 T) {K : ℕ} (hK : 0 ≤ Z s K)
    (hε : 0 ≤ ε) (hεT : ε*T < 1)
    (hcold : ∀ j ≥ K+2, negPart (Z s) j ≤ ε) :
    1 ≤ negPart (Z s) (K+1) * (T-s) := by
  by_contra! h
  let M := max ε (negPart (Z s) (K+1))
  have hd : 0 < T-s := sub_pos.mpr hs.2
  have hM : 0 ≤ M := hε.trans (le_max_left _ _)
  have he : ε*(T-s) < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [hs.1] : T-s ≤ T) hε).trans_lt hεT
  have hm : M*(T-s) < 1 := by
    unfold M
    rw [max_mul_of_nonneg _ _ hd.le]
    exact max_lt he h
  obtain ⟨j, hj, hlarge⟩ := exists_downstream_preheating hμ hμ1 hZ hunbd hs hM hK hm
  by_cases hEq : j = K+1
  · subst j
    exact (not_le_of_gt hlarge) (le_max_right _ _)
  · exact (not_le_of_gt hlarge) ((hcold j (by omega)).trans (le_max_left _ _))

private lemma local_closed_shift {μ T u v : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hu : 0 ≤ u) (hv : v < T) :
    ∀ t ∈ Icc u v, HasDerivWithinAt Z (F μ (Z t)) (Icc u v) t :=
  fun t ht => (hZ t ⟨hu.trans ht.1, ht.2.trans_lt hv⟩).mono
    (fun _ hs => ⟨hu.trans hs.1, hs.2.trans_lt hv⟩)

/-- The immediate successor cannot increase its negative part after its
predecessor has become nonnegative. -/
theorem immediate_negPart_le_after_flip {μ T u v : ℝ} (hμ : 0 ≤ μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (K : ℕ) (hK : 0 ≤ Z u K) :
    negPart (Z v) (K+1) ≤ negPart (Z u) (K+1) := by
  by_cases hpos : 0 ≤ Z v (K+1)
  · have hzero : negPart (Z v) (K+1) = 0 := max_eq_right (neg_nonpos.mpr hpos)
    rw [hzero]
    exact le_max_right _ _
  have hc := local_closed_shift hZ hu hv
  have hZn : ∀ t ∈ Icc u v, Z t (K+1) ≤ 0 := by
    intro t ht
    by_contra! h
    exact hpos (valley_sign hμ ht.2 (local_closed_shift hZ (hu.trans ht.1) hv)
      (K+1) h.le)
  have hZp : ∀ t ∈ Icc u v, 0 ≤ Z t K := by
    intro t ht
    exact valley_sign hμ ht.1 (local_closed_shift hZ hu (ht.2.trans_lt hv)) K hK
  have hraw : -(Z v (K+1)) ≤ -(Z u (K+1)) := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun t => -(Z t (K+1))) (f' := fun t => -(F μ (Z t) (K+1)))
      (fun t ht => ((hasDerivWithinAt_coord (hc t ht) (K+1)).neg).continuousWithinAt)
      (fun t ht => ((hasDerivWithinAt_coord (hc t (Ico_subset_Icc_self ht)) (K+1)).neg).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (B := fun _ => -(Z u (K+1))) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) (fun t ht => ?_) ⟨huv, le_rfl⟩
    have ht' : t ∈ Icc u v := Ico_subset_Icc_self ht
    change -(F μ (Z t) (K+1)) ≤ 0
    rw [F_apply, prev_succ]
    nlinarith [mul_nonneg hμ (sq_nonneg (Z t (K+1+1))),
      mul_nonpos_of_nonneg_of_nonpos (hZp t ht') (hZn t ht')]
  exact max_le_max hraw le_rfl

/-- If a flip occurs during a first-hit window with cold more distant shells,
the terminal clock cannot shrink by a factor greater than two over the
remaining post-flip part of that window. -/
theorem postflip_remaining_time_bound {μ T u v ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) {K : ℕ} (hK : 0 ≤ Z u K)
    (hε : 0 ≤ ε) (hεT : ε*T < 1)
    (hcold : ∀ j ≥ K+2, negPart (Z v) j ≤ ε)
    (hunit : negExposure Z (K+1) v ≤ 1) :
    v-u ≤ T-v := by
  have hKv := valley_sign hμ.le huv (local_closed_shift hZ hu hv) K hK
  have ha := one_le_remaining_mul_immediate_preheating hμ hμ1 hZ hunbd
    ⟨hu.trans huv, hv⟩ hKv hε hεT hcold
  let x : ℝ → ℝ := fun t => negPart (Z t) (K+1)
  have hC : ContinuousOn Z (Icc 0 v) :=
    fun t ht => (local_closed_shift hZ le_rfl hv t ht).continuousWithinAt
  have hx : ContinuousOn x (Icc 0 v) := by
    have hf : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact hf.comp_continuousOn
      ((((coord (K+1)).continuous.comp_continuousOn hC).neg).prodMk continuousOn_const)
  have h0u : IntervalIntegrable x MeasureTheory.volume 0 u :=
    (hx.mono (Icc_subset_Icc_right huv)).intervalIntegrable_of_Icc hu
  have huv' : IntervalIntegrable x MeasureTheory.volume u v :=
    (hx.mono (Icc_subset_Icc hu le_rfl)).intervalIntegrable_of_Icc huv
  have hm : x v * (v-u) ≤ ∫ t in u..v, x t := by
    have hp := intervalIntegral.integral_mono_on huv
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) u v :
        IntervalIntegrable (fun _ : ℝ => x v) MeasureTheory.volume u v)
      huv' (fun t ht =>
        immediate_negPart_le_after_flip hμ.le hZ (hu.trans ht.1) ht.2 hv K
          (valley_sign hμ.le ht.1 (local_closed_shift hZ hu (ht.2.trans_lt hv)) K hK))
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hp
  have hs := intervalIntegral.integral_add_adjacent_intervals h0u huv'
  have hnon : 0 ≤ (∫ t in (0:ℝ)..u, x t) :=
    intervalIntegral.integral_nonneg hu (fun t _ => le_max_right _ _)
  have hm' : x v * (v-u) ≤ 1 := by
    change (∫ t in (0:ℝ)..v, x t) ≤ 1 at hunit
    linarith
  have hxpos : 0 < x v := by
    by_contra! hnp
    have := mul_nonpos_of_nonpos_of_nonneg hnp (sub_nonneg.mpr hv.le)
    exact (not_le_of_gt zero_lt_one) (ha.trans this)
  exact (le_of_mul_le_mul_left (hm'.trans ha) hxpos)

end Obukhov
