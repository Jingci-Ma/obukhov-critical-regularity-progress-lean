import Obukhov.CofinalUnitTypeI

open Set Filter
open scoped Topology

noncomputable section
namespace Obukhov

def effectiveUnitLevel (μ T : ℝ) (Z : ℝ → L2) (j : ℕ) (t : ℝ) : ℝ :=
  (T-t)*effectiveSuffixDose μ Z j t

def FirstEffectiveUnitHit (μ a T : ℝ) (Z : ℝ → L2) (j : ℕ) (s : ℝ) : Prop :=
  s ∈ Ico a T ∧ effectiveUnitLevel μ T Z j s = 1 ∧
    ∀ t ∈ Ico a s, effectiveUnitLevel μ T Z j t < 1

theorem effectiveUnitLevel_le_raw {μ T t : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (ht : t ≤ T) (Z : ℝ → L2) (j : ℕ) :
    effectiveUnitLevel μ T Z j t ≤ (T-t)*|Z t j| := by
  have hb := square_coord_le_normalized_suffix hμ hμ1 (j+1) (Z t)
  have hEn := (sq_nonneg (Z t (j+1))).trans hb
  have h0 : 0 ≤ (Z t (j+1))^2 / frozenTailEnergy μ (j+1) (Z t) :=
    div_nonneg (sq_nonneg _) hEn
  have h1 : (Z t (j+1))^2 / frozenTailEnergy μ (j+1) (Z t) ≤ 1 := by
    rcases eq_or_lt_of_le hEn with h | h
    · simp [← h]
    · exact (div_le_one h).2 hb
  unfold effectiveUnitLevel effectiveSuffixDose
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  exact (mul_le_mul_of_nonneg_right (neg_le_abs _) h0).trans
    ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_one _))

/-- Local cap monotonicity retains the true terminal horizon T while
working on a compact proper subinterval. -/
theorem effectiveUnit_cone_antitone_local {μ a b T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : 0 ≤ a) (hb : b < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ)
    (hcap : ∀ t ∈ Icc a b, effectiveUnitLevel μ T Z j t ≤ 1) :
    AntitoneOn (fun t => properConeTail μ T Z t (j+1)) (Icc a b) := by
  have hcont : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ hw => ⟨ha.trans hw.1,hw.2.trans_lt hb⟩)).continuousWithinAt
  have hC : ContinuousOn (fun t => properConeTail μ T Z t (j+1)) (Icc a b) := by
    unfold properConeTail
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn.mul
      (((wmul _ _).continuous.comp_continuousOn hcont).inner hcont)
  have hTmem (t : ℝ) (ht : t ∈ interior (Icc a b)) : t ∈ Ioo 0 T := by
    rw [interior_Icc] at ht
    exact ⟨ha.trans_lt ht.1,ht.2.trans hb⟩
  have hD (t : ℝ) (ht : t ∈ interior (Icc a b)) :=
    normalizedTail_deriv (S := T) hμ.le hμ1 hZ (hTmem t ht) j
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hC
  · exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    have hA := sub_nonneg.mpr (ht'.2.trans hb.le)
    have hnorm := square_coord_le_normalized_suffix hμ.le hμ1 (j+1) (Z t)
    have hEn := (sq_nonneg (Z t (j+1))).trans hnorm
    rw [(hD t ht).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sub_nonpos.mpr
    rcases eq_or_lt_of_le hEn with hEz | hEp
    · have hz : (Z t (j+1))^2 = 0 :=
        le_antisymm (hnorm.trans hEz.symm.le) (sq_nonneg _)
      rw [hz,hEz.symm,mul_zero]
    · have hc := mul_le_mul_of_nonneg_right (hcap t ht') hEp.le
      simpa only [effectiveUnitLevel,effectiveSuffixDose,one_mul,mul_assoc,
        div_mul_cancel₀ _ hEp.ne'] using hc

theorem firstEffectiveUnitHit_cold {μ a T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : 0 ≤ a) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (j : ℕ)
    (hhit : FirstEffectiveUnitHit μ a T Z j s) :
    ∀ t ∈ Icc a s, properConeTail μ T Z t (j+1) ≤ properConeTail μ T Z a (j+1) := by
  have hcap (t : ℝ) (ht : t ∈ Icc a s) : effectiveUnitLevel μ T Z j t ≤ 1 := by
    rcases ht.2.lt_or_eq with h | rfl
    · exact (hhit.2.2 t ⟨ht.1,h⟩).le
    · exact hhit.2.1.le
  intro t ht
  exact effectiveUnit_cone_antitone_local hμ hμ1 ha hhit.1.2 hZ j hcap
    (left_mem_Icc.2 hhit.1.1) ht ht.1

theorem firstEffectiveUnitHit_order {μ a T s u : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : 0 ≤ a) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (j : ℕ)
    (hs : FirstEffectiveUnitHit μ a T Z j s)
    (hu : FirstEffectiveUnitHit μ a T Z (j+1) u)
    (hsmall : properConeTail μ T Z a (j+1) < 1) : s < u := by
  by_contra! h
  have hcone := firstEffectiveUnitHit_cold hμ hμ1 ha hZ j hs u ⟨hu.1.1,h⟩
  have hsq := (mul_le_mul_of_nonneg_left
    (square_coord_le_normalized_suffix hμ.le hμ1 (j+1) (Z u)) (sq_nonneg (T-u))).trans_lt
      (hcone.trans_lt hsmall)
  have hamp : (T-u)*|Z u (j+1)| < 1 := by
    have hsq' : ((T-u)*|Z u (j+1)|)^2 < 1 := by
      rw [mul_pow,sq_abs]
      exact hsq
    nlinarith
  exact (not_lt_of_ge (hu.2.1.ge))
    ((effectiveUnitLevel_le_raw hμ.le hμ1 hu.1.2.le Z (j+1)).trans_lt hamp)


/-- A proper crossing yields a genuine first hit; the denominator in the
effective coefficient stays strictly positive backward from that crossing. -/
theorem exists_firstEffectiveUnitHit {μ a T b : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : 0 ≤ a) (hb : b ∈ Ico a T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ)
    (hstart : effectiveUnitLevel μ T Z j a < 1)
    (hcross : 1 < effectiveUnitLevel μ T Z j b) :
    ∃ s, FirstEffectiveUnitHit μ a T Z j s := by
  let E := fun t => frozenTailEnergy μ (j+1) (Z t)
  let L := effectiveUnitLevel μ T Z j
  have hbpos : 0 < E b := by
    have hE := (sq_nonneg (Z b (j+1))).trans
      (square_coord_le_normalized_suffix hμ.le hμ1 (j+1) (Z b))
    rcases eq_or_lt_of_le hE with h | h
    · change 0 = E b at h
      unfold effectiveUnitLevel effectiveSuffixDose at hcross
      change 1 < (T-b)*((-Z b j)*((Z b (j+1))^2/E b)) at hcross
      simp [← h] at hcross
      norm_num at hcross
    · exact h
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < E t := by
    have hf := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ
      (ha.trans ht.1) ht.2 hb.2 j
    exact pos_of_mul_pos_left (hbpos.trans_le hf) (Real.exp_nonneg _)
  have hc : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1, ht.2.trans_lt hb.2⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ hw => ⟨ha.trans hw.1, hw.2.trans_lt hb.2⟩)).continuousWithinAt
  have hcc (i : ℕ) : ContinuousOn (fun t => Z t i) (Icc a b) :=
    (coord i).continuous.comp_continuousOn hc
  have hEc : ContinuousOn E (Icc a b) := by
    dsimp [E]
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((wmul _ _).continuous.comp_continuousOn hc).inner hc
  have hLc : ContinuousOn L (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn.mul
      ((hcc j).neg.mul (((hcc (j+1)).pow 2).div hEc fun t ht => (hpos t ht).ne'))
  let H : Set ℝ := Icc a b ∩ L ⁻¹' Ici 1
  have hH : IsCompact H := isCompact_Icc.of_isClosed_subset
    (hLc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, hs, hmin⟩ := hH.exists_isLeast
    (show H.Nonempty from ⟨b, right_mem_Icc.mpr hb.1, hcross.le⟩)
  have hint : 1 ∈ Icc (L a) (L s) := ⟨hstart.le, hs.2⟩
  obtain ⟨t, ht, hLt⟩ := intermediate_value_Icc hs.1.1
    (hLc.mono (Icc_subset_Icc_right hs.1.2)) hint
  have htH : t ∈ H := ⟨Icc_subset_Icc_right hs.1.2 ht, hLt.ge⟩
  have hts : t = s := ht.2.antisymm (hmin htH)
  refine ⟨s, ⟨hs.1.1, hs.1.2.trans_lt hb.2⟩, by simpa [hts] using hLt, ?_⟩
  intro v hv
  by_contra! hge
  exact (not_le_of_gt hv.2) (hmin ⟨⟨hv.1,hv.2.le.trans hs.1.2⟩,hge⟩)

theorem nonextendible_firstEffectiveUnitHits {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∃ N : ℕ, ∃ α : ℕ → ℝ, StrictMono α ∧
      (∀ i, FirstEffectiveUnitHit μ a T Z (N+i) (α i)) ∧
      (∀ i t, t ∈ Icc a (α (i+1)) →
        properConeTail μ T Z t (N+i+2) ≤ properConeTail μ T Z a (N+i+2)) := by
  have hδ : 0 < T-a := sub_pos.mpr ha.2
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
    continuousOn_const (div_pos (by norm_num : (0:ℝ) < 1) (sq_pos_of_pos hδ))
  have hsmall (j : ℕ) (hj : J ≤ j) : properConeTail μ T Z a j < 1 := by
    unfold properConeTail
    rw [mul_comm]
    apply (lt_div_iff₀ (sq_pos_of_pos hδ)).1
    exact (frozenTailEnergy_le_critical_tail hμ.le hμ1.le _ _).trans_lt
      (hJ j hj 0 ⟨le_rfl,le_rfl⟩)
  have hstart (j : ℕ) (hj : J ≤ j) : effectiveUnitLevel μ T Z j a < 1 := by
    apply (effectiveUnitLevel_le_raw hμ.le hμ1.le ha.2.le Z j).trans_lt
    have hsq := (mul_le_mul_of_nonneg_left
      (square_coord_le_normalized_suffix hμ.le hμ1.le j (Z a)) (sq_nonneg (T-a))).trans_lt (hsmall j hj)
    have hsq' : ((T-a)*|Z a j|)^2 < 1 := by rw [mul_pow,sq_abs]; exact hsq
    nlinarith
  have hev := nonextendible_cofinal_effective_unit_negative hμ hμ1 ha hZ hNo
  obtain ⟨L,hL⟩ := eventually_atTop.1 hev
  let N := max J L
  have hex (i : ℕ) : ∃ s, FirstEffectiveUnitHit μ a T Z (N+i) s := by
    obtain ⟨b,hb,hcross⟩ := hL (N+i) (by dsimp [N]; omega)
    exact exists_firstEffectiveUnitHit hμ hμ1.le ha.1 hb hZ _ (hstart _ (by dsimp [N]; omega)) hcross
  choose α hα using hex
  refine ⟨N,α,strictMono_nat_of_lt_succ (fun i => ?_),hα,fun i t ht => ?_⟩
  · exact firstEffectiveUnitHit_order hμ hμ1.le ha.1 hZ (N+i) (hα i)
      (by simpa [Nat.add_assoc] using hα (i+1)) (hsmall _ (by dsimp [N]; omega))
  · have hf := firstEffectiveUnitHit_cold hμ hμ1.le ha.1 hZ (N+(i+1))
      (hα (i+1)) t ht
    simpa [Nat.add_assoc] using hf


/-- A first-hit sequence cannot accumulate at any proper compact horizon. -/
theorem firstEffectiveUnitHits_tendsto_terminal {μ a T : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {N : ℕ} {α : ℕ → ℝ}
    (hα : ∀ i, FirstEffectiveUnitHit μ a T Z (N+i) (α i)) :
    Tendsto α atTop (𝓝 T) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    by_cases hab : a ≤ b
    · have hc : ContinuousOn Z (Icc a b) := fun t ht =>
          ((hZ t ⟨ha.1.trans ht.1, ht.2.trans_lt hb⟩).mono
            (show Icc a b ⊆ Ico 0 T from fun _ hw =>
              ⟨ha.1.trans hw.1,hw.2.trans_lt hb⟩)).continuousWithinAt
      obtain ⟨J,hJ⟩ := proper_uniform_square_tail hc
        (div_pos (by norm_num : (0:ℝ) < 1) (sq_pos_of_pos (sub_pos.2 ha.2)))
      filter_upwards [eventually_ge_atTop J] with i hi
      by_contra! hle
      have ht : α i ∈ Icc a b := ⟨(hα i).1.1,hle⟩
      have he := (frozenTailEnergy_le_critical_tail hμ hμ1 (N+i) (Z (α i))).trans_lt
        (hJ (N+i) (by omega) (α i) ht)
      have hsq := (square_coord_le_normalized_suffix hμ hμ1 (N+i) (Z (α i))).trans_lt he
      have hamp : (T-a)*|Z (α i) (N+i)| < 1 := by
        have hh := (lt_div_iff₀ (sq_pos_of_pos (sub_pos.2 ha.2))).1 hsq
        have hh' : ((T-a)*|Z (α i) (N+i)|)^2 < 1 := by
          rw [mul_pow,sq_abs]
          simpa only [mul_comm] using hh
        nlinarith
      have hlt := (effectiveUnitLevel_le_raw hμ hμ1 (hα i).1.2.le Z (N+i)).trans_lt
        ((mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 T) (abs_nonneg _)).trans_lt hamp)
      rw [(hα i).2.1] at hlt
      exact (lt_irrefl _ hlt)
    · exact Eventually.of_forall fun i => (lt_of_not_ge hab).trans_le (hα i).1.1
  · intro b hb
    exact Eventually.of_forall fun i => (hα i).1.2.trans hb

end Obukhov
