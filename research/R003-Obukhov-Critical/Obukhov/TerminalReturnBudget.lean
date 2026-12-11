import Obukhov.ColdBandCounterexample
import Obukhov.TerminalColdLink

open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Obukhov

/-- Reflect time and change sign to turn backward suffix control into
the same forward negative-exposure estimate. This bound includes zero
suffixes and needs no auxiliary trace or positive lower bound. -/
theorem frozenTailEnergy_le_later_positive_exposure {μ T u v : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (j : ℕ) :
    frozenTailEnergy μ (j+1) (Z u) ≤ frozenTailEnergy μ (j+1) (Z v) *
      Real.exp (2*(∫ t in u..v, max (Z t j) 0)) := by
  let Y := fun s => -Z (v-s)
  have hmaps : MapsTo (fun s : ℝ => v-s) (Icc 0 (v-u)) (Icc u v) := by
    intro s hs
    exact ⟨by linarith [hs.2],sub_le_self v hs.1⟩
  have hY (s : ℝ) (hs : s ∈ Icc 0 (v-u)) :
      HasDerivWithinAt Y (F μ (Y s)) (Icc 0 (v-u)) s := by
    have hsz := hmaps hs
    have hz := (hZ (v-s) ⟨hu.trans hsz.1,hsz.2.trans_lt hv⟩).mono
      (fun _ ht => ⟨hu.trans ht.1,ht.2.trans_lt hv⟩ : Icc u v ⊆ Ico 0 T)
    have hd := (hasDerivWithinAt_id s (Icc 0 (v-u))).const_sub v
    have hh := (hz.scomp s hd hmaps).neg
    simpa [Y, Function.comp_def, F_neg_state] using hh
  have hd0 : 0 ≤ v-u := sub_nonneg.mpr huv
  have h := frozenTailEnergy_le_exposure_closed hμ hμ1 hd0 hY j
  have he : negExposure Y j (v-u) = ∫ t in u..v, max (Z t j) 0 := by
    unfold negExposure
    simp only [negPart,Y,lp.coeFn_neg,Pi.neg_apply,neg_neg]
    simpa only [sub_sub_cancel,sub_zero] using
      (intervalIntegral.integral_comp_sub_left (f := fun t => max (Z t j) 0)
        (a := (0 : ℝ)) (b := v-u) v)
  have hneg (z : L2) : frozenTailEnergy μ (j+1) (-z) = frozenTailEnergy μ (j+1) z := by
    simp [frozenTailEnergy]
  simpa only [Y,sub_sub_cancel,sub_zero,hneg,he] using h

/-- A terminal cut can hide a larger earlier suffix only by spending
positive predecessor exposure. The terminal energy is the actual
strong physical-trace value, not a norm limsup. -/
theorem frozenTailEnergy_le_terminal_positive_return {μ T a : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (j : ℕ) {K : ℝ}
    (hcap : ∀ u v, u ∈ Ico a T → v ∈ Ico u T → (∫ t in u..v, max (Z t j) 0) ≤ K)
    (u : ℝ) (hu : u ∈ Ico a T) :
    frozenTailEnergy μ (j+1) (Z u) ≤ terminalNormalizedSuffix μ W (j+1)*Real.exp (2*K) := by
  have hT : 0 < T := ha.1.trans_lt ha.2
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hcoord (k : ℕ) : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)) := (coord k).continuous.continuousAt.tendsto.comp hW
  have hlim := (frozenTailEnergy_tendsto_terminalNormalizedSuffix hμ hμ1.le hZ hcoord hN j).mul_const
    (Real.exp (2*K))
  have hmem : ∀ᶠ v in 𝓝[Ico 0 T] T, v ∈ Ico u T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ←nhdsWithin_Ico_eq_nhdsLT hu.2]
    exact eventually_mem_nhdsWithin
  apply ge_of_tendsto hlim
  filter_upwards [hmem] with v hv
  exact (frozenTailEnergy_le_later_positive_exposure hμ.le hμ1.le hZ
    (ha.1.trans hu.1) hv.1 hv.2 j).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hcap u v hu hv]))
      (tsum_nonneg (fun _ => by positivity)))

/-- A bounded return-discounted terminal suffix along arbitrarily
distant cuts allows continuation, even with unbounded terminal shell values. -/
theorem extend_of_cofinal_terminal_return_budget {μ T a : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (K : ℕ → ℝ) (C : ℝ)
    (hcuts : ∃ᶠ j : ℕ in atTop,
      terminalNormalizedSuffix μ W (j+1)*Real.exp (2*K j) ≤ C ∧
        ∀ u v, u ∈ Ico a T → v ∈ Ico u T → (∫ t in u..v, max (Z t j) 0) ≤ K j) :
    ∃ U > T, ∃ Y : ℝ → L2, EqOn Y Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt Y (F μ (Y t)) (Icc 0 U) t := by
  by_contra hNo
  have hbig := (tendsto_atTop.1 ((tendsto_add_atTop_iff_nat 1).2
    (nonextendible_lateNormalizedSuffixSup_tendsto_atTop hμ hμ1 ha hZ hNo))) (C+1)
  obtain ⟨j,hj,hcut⟩ := (hcuts.and_eventually hbig).exists
  have hSmall : lateNormalizedSuffixSup μ a T Z (j+1) ≤ C := by
    apply csSup_le ⟨_,mem_range_self ⟨a,le_rfl,ha.2⟩⟩
    rintro _ ⟨⟨u,hu⟩,rfl⟩
    exact (frozenTailEnergy_le_terminal_positive_return hμ hμ1 ha hZ hW hN j hj.2 u hu).trans hj.1
  linarith only [hSmall,hcut]

/-- Only cofinally many cold terminal cuts are needed, provided the
left boundary of each such cut is nonpositive in the terminal trace.
Neither the total trace nor its positive part needs to be bounded. -/
theorem extend_of_cofinal_quiet_terminal_cuts {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (C : ℝ) (hcut : ∃ᶠ j : ℕ in atTop,
      W (j+2) ≤ 0 ∧ terminalNormalizedSuffix μ W (j+3) ≤ C) :
    ∃ U > T, ∃ Y : ℝ → L2, EqOn Y Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt Y (F μ (Y t)) (Icc 0 U) t := by
  by_contra hNo
  have ha : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hcoord (k : ℕ) : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)) := (coord k).continuous.continuousAt.tendsto.comp hW
  have hbig := (tendsto_atTop.1 ((tendsto_add_atTop_iff_nat 3).2
    (nonextendible_lateNormalizedSuffixSup_tendsto_atTop hμ hμ1 ha hZ hNo))) (C+1)
  obtain ⟨j,hj,hLarge⟩ := (hcut.and_eventually hbig).exists
  have hSmall : lateNormalizedSuffixSup μ 0 T Z (j+3) ≤ C := by
    apply csSup_le ⟨_,mem_range_self ⟨0,le_rfl,hT⟩⟩
    rintro _ ⟨⟨u,hu⟩,rfl⟩
    exact (frozenTailEnergy_le_terminalNormalizedSuffix_of_boundary_nonpos hμ hμ1.le hT
      hZ hcoord hN j hj.1 hu).trans hj.2
  linarith only [hLarge,hSmall]

/-- Cooling of a proper suffix must be paid by signed effective return
across that same boundary. The terminal limit can be used as a target
without assuming regularity at the terminal time. -/
theorem effective_return_before_terminal_of_hot_suffix {μ T u C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    {W : L2} (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖)
    (hu : u ∈ Ico 0 T) (j : ℕ) (hC : terminalNormalizedSuffix μ W (j+1) < C)
    (hHot : 0 < frozenTailEnergy μ (j+1) (Z u)) :
    ∃ v ∈ Ioo u T, (Real.log (frozenTailEnergy μ (j+1) (Z u))-Real.log C)/2 <
      ∫ t in u..v, -effectiveSuffixDose μ Z j t := by
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hcoord (k : ℕ) : Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)) := (coord k).continuous.continuousAt.tendsto.comp hW
  have hlim := frozenTailEnergy_tendsto_terminalNormalizedSuffix hμ hμ1 hZ hcoord hN j
  have hlt := (tendsto_order.1 hlim).2 C hC
  have hmem : ∀ᶠ v in 𝓝[Ico 0 T] T, v ∈ Ioo u T := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ico 0 T) (a := T),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.2)] with v hv huv
    exact ⟨huv,hv.2⟩
  obtain ⟨v,hv,hsmall⟩ := (hmem.and hlt).exists
  have hpos : 0 < frozenTailEnergy μ (j+1) (Z v) :=
    pos_of_mul_pos_left (hHot.trans_le (frozenTailEnergy_le_later_positive_exposure
      hμ.le hμ1 hZ hu.1 hv.1.le hv.2 j)) (Real.exp_nonneg _)
  have hlog := Real.log_lt_log hpos hsmall
  have he := effective_suffix_dose_exact hμ hμ1 hZ hu.1 hv.1.le hv.2 j hpos
  refine ⟨v,hv,?_⟩
  rw [intervalIntegral.integral_neg]
  linarith only [he,hlog]

/-- Any putative nonextension would charge the same boundary twice on
disjoint intervals whenever its terminal tail at that cut is cold.
Forward effective preheating occurs between the ordered hits; after
the second hit the sharp logarithmic return toll is forced by the
cold terminal value. The reverse toll grows like reciprocal-age log. -/
theorem nonextendible_cold_terminal_cut_round_trip {μ T a : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ Y : ℝ → L2, EqOn Y Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt Y (F μ (Y t)) (Icc 0 U) t) :
    ∃ W : L2, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W) ∧
      ∃ N : ℕ, ∃ α : ℕ → ℝ, StrictMono α ∧ Tendsto α atTop (𝓝 T) ∧
        (∀ i, FirstEffectiveUnitHit μ a T Z (N+i) (α i)) ∧
        (Tendsto (fun i => ∫ t in α i..α (i+1),
          effectiveSuffixDose μ Z (N+i) t - 1/(T-t)) atTop atTop) ∧
        ∀ i C, terminalNormalizedSuffix μ W (N+i+1) < C →
          ∃ v ∈ Ioo (α (i+1)) T,
            -Real.log (T-α (i+1))-Real.log C/2 <
              ∫ t in α (i+1)..v, -effectiveSuffixDose μ Z (N+i) t := by
  have hT : 0 < T := ha.1.trans_lt ha.2
  obtain ⟨W,hW,hN⟩ := exists_strong_physical_terminal_trace hμ hμ1 hT hZ
  obtain ⟨N,α,hmono,hlim,hhit,_,hdebt,_⟩ :=
    nonextendible_effective_front_large_window_average hμ hμ1 ha hZ hNo
  refine ⟨W,hW,N,α,hmono,hlim,hhit,hdebt,?_⟩
  intro i C hC
  let u := α (i+1)
  let j := N+i
  have hu : u ∈ Ico 0 T := ⟨ha.1.trans (hhit (i+1)).1.1,(hhit (i+1)).1.2⟩
  have hA : 0 < T-u := sub_pos.mpr hu.2
  have hraw : 1 ≤ (T-u)*|Z u (j+1)| := by
    have hh := effectiveUnitLevel_le_raw hμ.le hμ1.le hu.2.le Z (N+(i+1))
    rw [(hhit (i+1)).2.1,←Nat.add_assoc] at hh
    exact hh
  have hs : 1 ≤ ((T-u)*|Z u (j+1)|)^2 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hraw 2)
  rw [mul_pow,sq_abs] at hs
  have hE : 1 ≤ (T-u)^2*frozenTailEnergy μ (j+1) (Z u) :=
    hs.trans (mul_le_mul_of_nonneg_left
      (square_coord_le_normalized_suffix hμ.le hμ1.le _ _) (sq_nonneg _))
  have hpos := pos_of_mul_pos_right (zero_lt_one.trans_le hE) (sq_nonneg _)
  have hlog := Real.log_nonneg hE
  rw [Real.log_mul (pow_ne_zero _ hA.ne') hpos.ne',Real.log_pow] at hlog
  push_cast at hlog
  obtain ⟨v,hv,hreturn⟩ := effective_return_before_terminal_of_hot_suffix hμ hμ1.le hT hZ
    hW hN hu j hC hpos
  exact ⟨v,hv,by linarith only [hlog,hreturn]⟩

end Obukhov
