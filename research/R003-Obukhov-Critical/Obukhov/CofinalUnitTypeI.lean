import Obukhov.NonextensionNoSpectralGaps

open Set Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace Obukhov

/-- A unit terminal-age cap on one predecessor makes the next
terminal-age normalized suffix nonincreasing. -/
theorem terminal_cone_next_antitone_of_unit_cap {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : a ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ)
    (hcap : ∀ t ∈ Ico a T, (T-t)*negPart (Z t) j ≤ 1) :
    AntitoneOn (fun t => properConeTail μ T Z t (j+1)) (Ico a T) := by
  have hcont : ContinuousOn Z (Ico a T) := fun t ht =>
    ((hZ t ⟨ha.1.trans ht.1,ht.2⟩).mono
      (show Ico a T ⊆ Ico 0 T from fun _ hw => ⟨ha.1.trans hw.1,hw.2⟩)).continuousWithinAt
  have hC : ContinuousOn (fun t => properConeTail μ T Z t (j+1)) (Ico a T) := by
    unfold properConeTail
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn.mul
      (((wmul _ _).continuous.comp_continuousOn hcont).inner hcont)
  have hTmem (t : ℝ) (ht : t ∈ interior (Ico a T)) : t ∈ Ioo 0 T := by
    rw [interior_Ico] at ht
    exact ⟨ha.1.trans_lt ht.1,ht.2⟩
  have hD (t : ℝ) (ht : t ∈ interior (Ico a T)) :=
    normalizedTail_deriv (S := T) hμ.le hμ1 hZ (hTmem t ht) j
  apply antitoneOn_of_deriv_nonpos (convex_Ico a T) hC
  · exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    have hA := sub_nonneg.mpr ht'.2.le
    have hlt : (T-t)*(-Z t j) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hA).trans (hcap t ht')
    have hnorm := square_coord_le_normalized_suffix hμ.le hμ1 (j+1) (Z t)
    rw [(hD t ht).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
      ((mul_le_mul_of_nonneg_right hlt (sq_nonneg _)).trans (by simpa using hnorm)))

/-- In a nonextendible solution, every sufficiently high shell,
not merely selected ones, must exceed the unit dimensionless
negative-amplitude threshold after any proper time anchor. -/
theorem nonextendible_cofinal_unit_typeI_negative {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∀ᶠ j : ℕ in atTop, ∃ u ∈ Ico a T, 1 < (T-u)*negPart (Z u) j := by
  have hδ : 0 < T-a := sub_pos.mpr ha.2
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
    continuousOn_const (div_pos (by norm_num : (0:ℝ) < 1) (sq_pos_of_pos hδ))
  let Good := fun j : ℕ => ∀ t ∈ Ico a T, (T-t)*negPart (Z t) j ≤ 1
  have hstep (j : ℕ) (hj : J ≤ j) (hg : Good j) : Good (j+1) := by
    intro t ht
    have hm := terminal_cone_next_antitone_of_unit_cap hμ hμ1.le ha hZ j hg
      (show a ∈ Ico a T from ⟨le_rfl,ha.2⟩) ht ht.1
    have hsmall : properConeTail μ T Z a (j+1) ≤ 1 := by
      unfold properConeTail
      rw [mul_comm]
      apply (le_div_iff₀ (sq_pos_of_pos hδ)).1
      exact (frozenTailEnergy_le_critical_tail hμ.le hμ1.le _ _).trans
        (hJ (j+1) (hj.trans (Nat.le_succ _)) 0 ⟨le_rfl,le_rfl⟩).le
    have hs := (mul_le_mul_of_nonneg_left (square_coord_le_normalized_suffix hμ.le hμ1.le
      (j+1) (Z t)) (sq_nonneg (T-t))).trans (hm.trans hsmall)
    have hp : (T-t)*|Z t (j+1)| ≤ 1 := by
      apply le_of_sq_le_sq' (by norm_num : (0:ℝ) ≤ 1)
      rw [mul_pow,sq_abs,one_pow]
      exact hs
    exact (mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _))
      (sub_nonneg.mpr ht.2.le)).trans hp
  refine eventually_atTop.2 ⟨J,fun j hj => ?_⟩
  by_contra! hbad
  have hHigh (i : ℕ) : Good (j+i) := by
    induction i with
    | zero => simpa [Good] using hbad
    | succ i hi => exact hstep (j+i) (hj.trans (Nat.le_add_right _ _)) hi
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let r := Real.sqrt μ
  let M := max 1 ((T-a)*(D/r^j))
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r ≤ 1 := by dsimp [r]; simpa using Real.sqrt_le_sqrt hμ1.le
  have hBound (t : ℝ) (ht : t ∈ Ico a T) (k : ℕ) : (T-t)*negPart (Z t) k ≤ M := by
    by_cases hk : j ≤ k
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
      exact (hHigh i t ht).trans (le_max_left _ _)
    · have hscaled := abs_apply_le (terminalPhysicalScale μ hμ1.le (Z t)) k
      rw [terminalPhysicalScale_apply,abs_mul,abs_of_nonneg (pow_nonneg hr.le _),
        terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨ha.1.trans ht.1,ht.2⟩] at hscaled
      have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 (not_le.mp hk).le)
        (abs_nonneg _)).trans hscaled
      have hZcap : |Z t k| ≤ D/r^j :=
        (le_div_iff₀ (pow_pos hr _)).2 (by rwa [mul_comm])
      have hpart : negPart (Z t) k ≤ D/r^j := (max_le (neg_le_abs _) (abs_nonneg _)).trans hZcap
      exact (mul_le_mul (sub_le_sub_left ht.1 _) hpart (le_max_right _ _) hδ.le).trans
        (le_max_right _ _)
  obtain ⟨B,hB⟩ := norm_bounded_of_typeI_negPart_near_terminal hμ hμ1 ha hZ hBound
  exact hNo (extend_of_preterminal_norm_bound hμ.le hμ1.le (ha.1.trans_lt ha.2) hZ hB)

/-- The effective delivery (boundary-energy fraction times signed
negative amplitude) is the coefficient relevant to monotonicity of
the next terminal cone. A unit bound remains enough even if the
raw amplitude is larger. -/
theorem terminal_cone_next_antitone_of_effective_unit_cap {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : a ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ)
    (hcap : ∀ t ∈ Ico a T, (T-t)*effectiveSuffixDose μ Z j t ≤ 1) :
    AntitoneOn (fun t => properConeTail μ T Z t (j+1)) (Ico a T) := by
  have hcont : ContinuousOn Z (Ico a T) := fun t ht =>
    ((hZ t ⟨ha.1.trans ht.1,ht.2⟩).mono
      (show Ico a T ⊆ Ico 0 T from fun _ hw => ⟨ha.1.trans hw.1,hw.2⟩)).continuousWithinAt
  have hC : ContinuousOn (fun t => properConeTail μ T Z t (j+1)) (Ico a T) := by
    unfold properConeTail
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn.mul
      (((wmul _ _).continuous.comp_continuousOn hcont).inner hcont)
  have hTmem (t : ℝ) (ht : t ∈ interior (Ico a T)) : t ∈ Ioo 0 T := by
    rw [interior_Ico] at ht
    exact ⟨ha.1.trans_lt ht.1,ht.2⟩
  have hD (t : ℝ) (ht : t ∈ interior (Ico a T)) :=
    normalizedTail_deriv (S := T) hμ.le hμ1 hZ (hTmem t ht) j
  apply antitoneOn_of_deriv_nonpos (convex_Ico a T) hC
  · exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    have hA := sub_nonneg.mpr ht'.2.le
    have hnorm := square_coord_le_normalized_suffix hμ.le hμ1 (j+1) (Z t)
    have hEn := (sq_nonneg (Z t (j+1))).trans hnorm
    rw [(hD t ht).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sub_nonpos.mpr
    rcases eq_or_lt_of_le hEn with hEz | hEp
    · have hz : (Z t (j+1))^2 = 0 := le_antisymm (hnorm.trans hEz.symm.le) (sq_nonneg _)
      rw [hz,hEz.symm,mul_zero]
    · have hc := mul_le_mul_of_nonneg_right (hcap t ht') hEp.le
      simpa only [effectiveSuffixDose,one_mul,mul_assoc,div_mul_cancel₀ _ hEp.ne'] using hc

/-- No distant shell can have an effectively subcritical terminal
history if the solution is nonextendible. It must exceed one at a
time when its boundary-successor participation is nonzero. -/
theorem nonextendible_cofinal_effective_unit_negative {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∀ᶠ j : ℕ in atTop, ∃ u ∈ Ico a T, 1 < (T-u)*effectiveSuffixDose μ Z j u := by
  have hδ : 0 < T-a := sub_pos.mpr ha.2
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
    continuousOn_const (div_pos (by norm_num : (0:ℝ) < 1) (sq_pos_of_pos hδ))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (nonextendible_cofinal_unit_typeI_negative hμ hμ1 ha hZ hNo)
  have hShift : ∀ᶠ j : ℕ in atTop, ∃ u ∈ Ico a T, 1 < (T-u)*negPart (Z u) (j+1) :=
    eventually_atTop.2 ⟨N,fun j hj => hN (j+1) (hj.trans (Nat.le_succ _))⟩
  filter_upwards [eventually_ge_atTop J,hShift] with j hj hneg
  by_contra! hbad
  obtain ⟨t,ht,htbad⟩ := hneg
  have hm := terminal_cone_next_antitone_of_effective_unit_cap hμ hμ1.le ha hZ j hbad
    (show a ∈ Ico a T from ⟨le_rfl,ha.2⟩) ht ht.1
  have hsmall : properConeTail μ T Z a (j+1) ≤ 1 := by
    unfold properConeTail
    rw [mul_comm]
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).1
    exact (frozenTailEnergy_le_critical_tail hμ.le hμ1.le _ _).trans
      (hJ (j+1) (hj.trans (Nat.le_succ _)) 0 ⟨le_rfl,le_rfl⟩).le
  have hsq := (mul_le_mul_of_nonneg_left (square_coord_le_normalized_suffix hμ.le hμ1.le
    (j+1) (Z t)) (sq_nonneg (T-t))).trans (hm.trans hsmall)
  have hp : (T-t)*|Z t (j+1)| ≤ 1 := by
    apply le_of_sq_le_sq' (by norm_num : (0:ℝ) ≤ 1)
    rw [mul_pow,sq_abs,one_pow]
    exact hsq
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _))
    (sub_nonneg.mpr ht.2.le)).trans hp)) htbad

end Obukhov
