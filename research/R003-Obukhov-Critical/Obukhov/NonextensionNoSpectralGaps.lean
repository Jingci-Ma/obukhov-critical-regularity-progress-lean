import Obukhov.PeakSeedDebt
import Obukhov.FrozenAheadTail

open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Obukhov

/-- The supremum over a late proper interval at a single normalized
suffix. This supremum is finite for each fixed shell, even if no
uniform bound over the larger shell indices exists. -/
def lateNormalizedSuffixSup (μ a T : ℝ) (Z : ℝ → L2) (j : ℕ) : ℝ :=
  sSup (Set.range (fun t : {t : ℝ // t ∈ Ico a T} => frozenTailEnergy μ j (Z t)))

theorem lateNormalizedSuffixSup_bdd {μ T a : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : a ∈ Ico 0 T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ) :
    BddAbove (Set.range (fun t : {t : ℝ // t ∈ Ico a T} => frozenTailEnergy μ j (Z t))) := by
  let D := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
  refine ⟨D^2/μ^j,?_⟩
  rintro _ ⟨⟨t,ht⟩,rfl⟩
  apply (le_div_iff₀ (pow_pos hμ _)).2
  rw [mul_comm]
  have hh := frozenTailEnergy_physical_remainder hμ.le hμ1 j (Z t)
  rw [terminalPhysicalScale_norm_conserved hμ.le hμ1 hZ ⟨ha.1.trans ht.1,ht.2⟩] at hh
  exact hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (pow_nonneg hμ.le i) (sq_nonneg _))))

theorem suffix_le_lateNormalizedSuffixSup {μ T a : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : a ∈ Ico 0 T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {t : ℝ} (ht : t ∈ Ico a T) (j : ℕ) :
    frozenTailEnergy μ j (Z t) ≤ lateNormalizedSuffixSup μ a T Z j :=
  le_csSup (lateNormalizedSuffixSup_bdd hμ hμ1 ha hZ j)
    (mem_range_self (⟨t,ht⟩ : {t : ℝ // t ∈ Ico a T}))

theorem square_coord_le_normalized_suffix {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : (z j)^2 ≤ frozenTailEnergy μ j z := by
  rw [frozenTailEnergy_peel hμ hμ1 j z]
  exact le_add_of_nonneg_right (mul_nonneg hμ (tsum_nonneg (fun _ => by positivity)))

private theorem late_exposure_le_of_predecessor_cap {μ a T L : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : a ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ)
    (hL : 0 ≤ L) (hPrev : lateNormalizedSuffixSup μ a T Z j ≤ L)
    {u : ℝ} (hu : u ∈ Ico a T) :
    (∫ t in a..u, negPart (Z t) j) ≤ (T-a)*Real.sqrt L := by
  have hcont : ContinuousOn Z (Icc a u) := fun t ht =>
    ((hZ t ⟨ha.1.trans ht.1,ht.2.trans_lt hu.2⟩).mono
      (show Icc a u ⊆ Ico 0 T from fun _ hv => ⟨ha.1.trans hv.1,hv.2.trans_lt hu.2⟩)).continuousWithinAt
  have hn : ContinuousOn (fun t => negPart (Z t) j) (Icc a u) := by
    change ContinuousOn (fun t => max (-(Z t j)) 0) (Icc a u)
    have hm : Continuous (fun xy : ℝ × ℝ => max xy.1 xy.2) := continuous_fst.max continuous_snd
    exact hm.comp_continuousOn
      ((((coord j).continuous.comp_continuousOn hcont).neg).prodMk continuousOn_const)
  have hp (t : ℝ) (ht : t ∈ Icc a u) : |Z t j| ≤ Real.sqrt L := by
    apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt hL]
    exact (square_coord_le_normalized_suffix hμ.le hμ1 j (Z t)).trans
      ((suffix_le_lateNormalizedSuffixSup hμ hμ1 ha hZ ⟨ht.1,ht.2.trans_lt hu.2⟩ j).trans hPrev)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hu.1
    (hn.intervalIntegrable_of_Icc hu.1)
    (continuous_const.intervalIntegrable a u : IntervalIntegrable (fun _ => Real.sqrt L) volume a u)
    (fun t ht => (max_le (neg_le_abs _) (abs_nonneg _)).trans (hp t ht))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hu.2.le a) (Real.sqrt_nonneg _))

theorem lateNormalizedSuffixSup_step_of_exposure_cap {μ a T K : ℝ} (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (j : ℕ) (hcap : ∀ u ∈ Ico a T, (∫ t in a..u, negPart (Z t) j) ≤ K) :
    lateNormalizedSuffixSup μ a T Z (j+1) ≤ frozenTailEnergy μ (j+1) (Z a)*Real.exp (2*K) := by
  apply csSup_le ⟨_,mem_range_self ⟨a,le_rfl,ha.2⟩⟩
  rintro _ ⟨⟨u,hu⟩,rfl⟩
  exact (frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ ha.1 hu.1 hu.2 j).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hcap u hu]))
      (tsum_nonneg (fun _ => by positivity)))

/-- A bounded suffix supremum bounds the next one by its fixed
initial seed times a finite amplification factor. -/
theorem lateNormalizedSuffixSup_step {μ a T L : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : a ∈ Ico 0 T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (j : ℕ) (hL : 0 ≤ L) (hPrev : lateNormalizedSuffixSup μ a T Z j ≤ L) :
    lateNormalizedSuffixSup μ a T Z (j+1) ≤
      frozenTailEnergy μ (j+1) (Z a)*Real.exp (2*((T-a)*Real.sqrt L)) :=
  lateNormalizedSuffixSup_step_of_exposure_cap hμ hμ1 ha hZ j
    (fun _ hu => late_exposure_le_of_predecessor_cap hμ hμ1 ha hZ j hL hPrev hu)

/-- Hypothetical nonextension requires arbitrarily high raw-amplitude
events at every sufficiently remote shell's suffix, not only along a
sparse subsequence of normalized suffixes. -/
theorem nonextendible_lateNormalizedSuffixSup_tendsto_atTop {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    Tendsto (fun j => lateNormalizedSuffixSup μ a T Z j) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  let L := max 1 b
  let P := Real.exp (2*((T-a)*Real.sqrt L))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hP : 0 < P := Real.exp_pos _
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
    continuousOn_const (div_pos hL hP)
  have hstep (j : ℕ) (hj : J ≤ j) (hm : lateNormalizedSuffixSup μ a T Z j ≤ L) :
      lateNormalizedSuffixSup μ a T Z (j+1) ≤ L := by
    refine (lateNormalizedSuffixSup_step hμ hμ1.le ha hZ j hL.le hm).trans ?_
    apply (le_div_iff₀ hP).1
    exact (frozenTailEnergy_le_critical_tail hμ.le hμ1.le (j+1) (Z a)).trans
      (hJ (j+1) (hj.trans (Nat.le_succ _)) 0 ⟨le_rfl,le_rfl⟩).le
  refine eventually_atTop.2 ⟨J,fun n hn => (le_max_right 1 b).trans ?_⟩
  apply le_of_lt
  by_contra hgt
  have hbad : lateNormalizedSuffixSup μ a T Z n ≤ L := le_of_not_gt hgt
  have hTail (i : ℕ) : lateNormalizedSuffixSup μ a T Z (n+i) ≤ L := by
    induction i with
    | zero => simpa using hbad
    | succ i hi =>
      exact hstep (n+i) (hn.trans (Nat.le_add_right _ _)) hi
  obtain ⟨u,hu,j,hj,_,hE⟩ := nonextendible_remote_positive_age_exposure hμ hμ1 ha hZ hNo n
    ((T-a)*Real.sqrt L)
  have hcap : lateNormalizedSuffixSup μ a T Z j ≤ L := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hTail i
  let v := u+3*(T-u)/4
  have huv : u ≤ v := by dsimp [v]; linarith only [hu.2]
  have hvT : v < T := by dsimp [v]; linarith only [hu.2]
  have hcont : ContinuousOn Z (Icc u v) := fun t ht =>
    ((hZ t ⟨(ha.1.trans hu.1).trans ht.1,ht.2.trans_lt hvT⟩).mono
      (show Icc u v ⊆ Ico 0 T from fun _ hy => ⟨(ha.1.trans hu.1).trans hy.1,hy.2.trans_lt hvT⟩)).continuousWithinAt
  have hp (t : ℝ) (ht : t ∈ Icc u v) : |Z t j| ≤ Real.sqrt L := by
    apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt hL.le]
    exact (square_coord_le_normalized_suffix hμ.le hμ1.le j (Z t)).trans
      ((suffix_le_lateNormalizedSuffixSup hμ hμ1.le ha hZ
        ⟨hu.1.trans ht.1,ht.2.trans_lt hvT⟩ j).trans hcap)
  have hi := intervalIntegral.integral_mono_on (μ := volume) huv
    ((continuousOn_shellPos hcont j).intervalIntegrable_of_Icc huv)
    (continuous_const.intervalIntegrable u v : IntervalIntegrable (fun _ => Real.sqrt L) volume u v)
    (fun t ht => (max_le (le_abs_self _) (abs_nonneg _)).trans (hp t ht))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact (not_lt_of_ge (hi.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hu.1,hvT]) (Real.sqrt_nonneg _)))) hE

/-- After any fixed proper anchor, every sufficiently remote shell
must accumulate arbitrarily prescribed negative dose, rather than
only attaining one unit or along a selected subsequence. -/
theorem nonextendible_eventually_each_shell_negative_dose {μ a T K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∀ᶠ j : ℕ in atTop, ∃ u ∈ Ico a T, K < ∫ t in a..u, negPart (Z t) j := by
  have hP : 0 < Real.exp (2*K) := Real.exp_pos _
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
    continuousOn_const (div_pos (by norm_num : (0:ℝ) < 1) hP)
  have hSup := (tendsto_add_atTop_iff_nat 1).2
    (nonextendible_lateNormalizedSuffixSup_tendsto_atTop hμ hμ1 ha hZ hNo)
  filter_upwards [eventually_ge_atTop J,(tendsto_atTop.1 hSup) 1] with j hj hbig
  by_contra! hc
  have hlow := lateNormalizedSuffixSup_step_of_exposure_cap hμ hμ1.le ha hZ j hc
  have hsmall := (frozenTailEnergy_le_critical_tail hμ.le hμ1.le (j+1) (Z a)).trans_lt
    (hJ (j+1) (hj.trans (Nat.le_succ _)) 0 ⟨le_rfl,le_rfl⟩)
  exact (not_lt_of_ge hbig) (hlow.trans_lt ((lt_div_iff₀ hP).1 hsmall))

/-- The exact fixed-anchor seed budget survives summation over all
suffixes. The proper trajectory can be extended coordinatewise for
this finite-shell integration; a critical-norm trace is not needed. -/
theorem late_suffix_attenuated_seed_summable {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {U : ℝ → ℕ → ℝ}
    (hU : ∀ j, Continuous (fun t => U t j))
    (hEq : ∀ t ∈ Ico 0 T, ∀ j, U t j = Z t j) :
    Summable (fun j : ℕ => lateNormalizedSuffixSup μ a T Z (j+1) *
      Real.exp (-2*(∫ t in a..T, max (-U t j) 0))) := by
  let A := fun j => ∫ t in a..T, max (-U t j) 0
  have hsum : Summable (fun j : ℕ => frozenTailEnergy μ (j+1) (Z a)) := by
    simpa only [Nat.add_comm] using (frozenTailEnergy_sum_le hμ.le hμ1 1 (Z a)).1
  refine Summable.of_nonneg_of_le ?_ ?_ hsum
  · intro j
    have hf : 0 ≤ lateNormalizedSuffixSup μ a T Z (j+1) :=
      (tsum_nonneg (fun _ => by positivity)).trans
        (suffix_le_lateNormalizedSuffixSup hμ hμ1.le ha hZ
          (t := a) ⟨le_rfl,ha.2⟩ (j+1))
    exact mul_nonneg hf (Real.exp_nonneg _)
  · intro j
    have hG : Continuous (fun t => max (-U t j) 0) :=
      (hU j).neg.max continuous_const
    have hcap (u : ℝ) (hu : u ∈ Ico a T) :
        (∫ t in a..u, negPart (Z t) j) ≤ A j := by
      have hEqI : (∫ t in a..u, negPart (Z t) j) = ∫ t in a..u, max (-U t j) 0 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hu.1]
        intro t ht
        change max (-(Z t j)) 0 = max (-U t j) 0
        rw [hEq t ⟨ha.1.trans ht.1,ht.2.trans_lt hu.2⟩ j]
      rw [hEqI]
      exact intervalIntegral.integral_mono_interval (μ := volume)
        le_rfl hu.1 hu.2.le (Eventually.of_forall (fun _ => le_max_right _ _))
        (hG.intervalIntegrable a T)
    have hh := mul_le_mul_of_nonneg_right
      (lateNormalizedSuffixSup_step_of_exposure_cap hμ hμ1.le ha hZ j hcap)
      (Real.exp_nonneg (-2*A j))
    rw [show frozenTailEnergy μ (j+1) (Z a)*Real.exp (2*A j)*Real.exp (-2*A j) =
      frozenTailEnergy μ (j+1) (Z a) by
        rw [mul_assoc,←Real.exp_add]
        simp] at hh
    exact hh

end Obukhov
