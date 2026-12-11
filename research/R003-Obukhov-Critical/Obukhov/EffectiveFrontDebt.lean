import Obukhov.CofinalUnitTypeI
import Obukhov.EffectiveUnitFront
import Obukhov.NoDefectTraceContinuation
import Obukhov.TerminalLogBounds

open Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
noncomputable section
namespace Obukhov

/-- Exact logarithmic growth of the terminal-age normalized cone.
Subtract one reciprocal-age unit from the signed effective dose to
measure true growth in the cone, rather than raw suffix growth. -/
theorem terminal_normalized_effective_debt_exact {μ T a b : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (j : ℕ)
    (hpositive : 0 < frozenTailEnergy μ (j+1) (Z b)) :
    2*(∫ t in a..b, effectiveSuffixDose μ Z j t - 1/(T-t)) =
      Real.log (properConeTail μ T Z b (j+1)) -
        Real.log (properConeTail μ T Z a (j+1)) := by
  let E := fun t => frozenTailEnergy μ (j+1) (Z t)
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < E t := by
    have hf := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ
      (ha.trans ht.1) ht.2 hb j
    exact pos_of_mul_pos_left (hpositive.trans_le hf) (Real.exp_nonneg _)
  have hc : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ hw => ⟨ha.trans hw.1,hw.2.trans_lt hb⟩)).continuousWithinAt
  have hcc (i : ℕ) : ContinuousOn (fun t => Z t i) (Icc a b) :=
    (coord i).continuous.comp_continuousOn hc
  have hEc : ContinuousOn E (Icc a b) := by
    dsimp [E]
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((wmul _ _).continuous.comp_continuousOn hc).inner hc
  have hden (t : ℝ) (ht : t ∈ Icc a b) : E t ≠ 0 := (hpos t ht).ne'
  have hf : ContinuousOn (fun t => effectiveSuffixDose μ Z j t) (Icc a b) :=
    (hcc j).neg.mul (((hcc (j+1)).pow 2).div hEc hden)
  have hi : ContinuousOn (fun t : ℝ => 1/(T-t)) (Icc a b) :=
    continuousOn_const.div (continuous_const.sub continuous_id).continuousOn (fun t ht =>
      (sub_pos.mpr (ht.2.trans_lt hb)).ne')
  have hd := effective_suffix_dose_exact hμ hμ1 hZ ha hab hb j hpositive
  have haT := hab.trans_lt hb
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab)
    (hi.intervalIntegrable_of_Icc hab),integral_inv_remaining hab hb]
  unfold properConeTail
  rw [Real.log_mul (pow_ne_zero _ (sub_pos.mpr hb).ne') hpositive.ne',
    Real.log_mul (pow_ne_zero _ (sub_pos.mpr haT).ne') (hpos a ⟨le_rfl,hab⟩).ne',
    Real.log_pow,Real.log_pow]
  push_cast
  linarith only [hd]

/-- If a successor's age-normalized cone starts beneath its tiny
seed and then reaches unit height, this interval pays the full
effective logarithmic seed debt above the reciprocal-age baseline. -/
theorem terminal_normalized_effective_window_debt {μ T a b H : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (j : ℕ)
    (hBefore : properConeTail μ T Z a (j+1) ≤ Real.exp (-2*H))
    (hAfter : 1 ≤ properConeTail μ T Z b (j+1)) :
    H ≤ ∫ t in a..b, effectiveSuffixDose μ Z j t - 1/(T-t) := by
  have hpos : 0 < frozenTailEnergy μ (j+1) (Z b) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hAfter) (sq_nonneg _)
  have hf := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ ha hab hb j
  have hEa : 0 < frozenTailEnergy μ (j+1) (Z a) :=
    pos_of_mul_pos_left (hpos.trans_le hf) (Real.exp_nonneg _)
  have hca : 0 < properConeTail μ T Z a (j+1) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr (hab.trans_lt hb))) hEa
  have hloga := Real.log_le_log hca hBefore
  have hlogb := Real.log_nonneg hAfter
  rw [Real.log_exp] at hloga
  linarith only [hloga,hlogb,terminal_normalized_effective_debt_exact hμ hμ1 hZ ha hab hb j hpos]

/-- Effective boundary delivery never exceeds the absolute amplitude
of the predecessor. This also covers an empty successor suffix. -/
theorem effectiveSuffixDose_le_abs {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (Z : ℝ → L2) (j : ℕ) (t : ℝ) :
    effectiveSuffixDose μ Z j t ≤ |Z t j| := by
  let E := frozenTailEnergy μ (j+1) (Z t)
  let X := (Z t (j+1))^2
  have hx : 0 ≤ X := sq_nonneg _
  have hXE : X ≤ E := square_coord_le_normalized_suffix hμ hμ1 (j+1) (Z t)
  have he : 0 ≤ E := hx.trans hXE
  have hp : 0 ≤ X/E := div_nonneg hx he
  have hq : X/E ≤ 1 := by
    rcases eq_or_lt_of_le he with h | h
    · rw [←h,div_zero]
      norm_num
    · exact (div_le_one h).2 hXE
  exact (mul_le_mul_of_nonneg_right (neg_le_abs (Z t j)) hp).trans
    ((mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_eq (mul_one _))

/-- Physical conservation bounds the log clock at any effective unit
hit by an affine function of shell index. -/
theorem effective_unit_hit_log_clock_le_linear {μ T t : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ht : t ∈ Ico 0 T) (j : ℕ)
    (hhit : 1 ≤ (T-t)*effectiveSuffixDose μ Z j t) :
    -Real.log (T-t) ≤ (j:ℝ)*(-Real.log (Real.sqrt μ)) +
      Real.log ‖terminalPhysicalScale μ hμ1 (Z 0)‖ := by
  let r := Real.sqrt μ
  let D := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
  let A := T-t
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hA : 0 < A := sub_pos.mpr ht.2
  have hscale := abs_apply_le (terminalPhysicalScale μ hμ1 (Z t)) j
  rw [terminalPhysicalScale_apply,abs_mul,abs_of_nonneg (pow_nonneg hr.le _),
    terminalPhysicalScale_norm_conserved hμ.le hμ1 hZ ht] at hscale
  have hc : r^j ≤ A*D := calc
    _ = r^j*1 := (mul_one _).symm
    _ ≤ r^j*(A*|Z t j|) := mul_le_mul_of_nonneg_left
      (hhit.trans (mul_le_mul_of_nonneg_left (effectiveSuffixDose_le_abs hμ.le hμ1 Z j t) hA.le))
      (pow_nonneg hr.le _)
    _ = A*(r^j*|Z t j|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale hA.le
  have hD : 0 < D := pos_of_mul_pos_right ((pow_pos hr _).trans_le hc) hA.le
  have hlog := Real.log_le_log (pow_pos hr j) hc
  rw [Real.log_pow,Real.log_mul hA.ne' hD.ne'] at hlog
  dsimp [A,r,D] at hlog
  linarith

/-- Diverging debts on a linearly growing increasing clock cannot
be paid with a uniformly bounded average per clock interval. -/
theorem cofinal_high_average_of_linear_clock {A B : ℝ} {clock debt : ℕ → ℝ}
    (hclock : Monotone clock) (hlin : ∀ n, clock n ≤ A+B*(n:ℝ))
    (hdebt : Tendsto debt atTop atTop) (K : ℝ) (N : ℕ) :
    ∃ n ≥ N, K*(clock (n+1)-clock n) < debt n := by
  by_contra! hCap
  let L := max K 0
  have hL : 0 ≤ L := le_max_right _ _
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hdebt) (L*B+1))
  let P := max N J
  have hstep (n : ℕ) : L*B+1 ≤ L*(clock (P+n+1)-clock (P+n)) := by
    have hJN : J ≤ P+n := (le_max_right _ _).trans (Nat.le_add_right _ _)
    have hNN : N ≤ P+n := (le_max_left _ _).trans (Nat.le_add_right _ _)
    exact ((hJ (P+n) hJN).trans (hCap (P+n) hNN)).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (sub_nonneg.mpr (hclock (Nat.le_succ _))))
  have hsum (n : ℕ) : (L*B+1)*(n:ℝ) ≤ L*(clock (P+n)-clock P) := by
    induction n with
    | zero => simp
    | succ n hn =>
      have hs := hstep n
      rw [Nat.cast_succ]
      change (L*B+1)*((n:ℝ)+1) ≤ L*(clock (P+n+1)-clock P)
      nlinarith only [hn,hs]
  obtain ⟨n,hn⟩ := exists_nat_gt (L*(A+B*(P:ℝ)-clock P))
  have hup := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (hlin (P+n)) (clock P)) hL
  rw [Nat.cast_add] at hup
  nlinarith only [hn,hsum n,hup]

/-- For hypothetical nonextension the effective unit front has
ordered windows, each paying a diverging signed effective debt.
The clock has only linear growth in shell index, so the average
effective excess per log-time unit is itself unbounded along the
ordered windows, not just pointwise at unrelated peaks. -/
theorem nonextendible_effective_front_large_window_average {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∃ N : ℕ, ∃ α : ℕ → ℝ, StrictMono α ∧ Tendsto α atTop (𝓝 T) ∧
      (∀ i, FirstEffectiveUnitHit μ a T Z (N+i) (α i)) ∧
      (∀ i t, t ∈ Icc a (α (i+1)) →
        properConeTail μ T Z t (N+i+2) ≤ properConeTail μ T Z a (N+i+2)) ∧
      (Tendsto (fun i => ∫ t in α i..α (i+1),
        effectiveSuffixDose μ Z (N+i) t - 1/(T-t)) atTop atTop) ∧
      ∀ (K : ℝ) (J : ℕ), ∃ i ≥ J,
        K*(Real.log (T-α i)-Real.log (T-α (i+1))) <
          ∫ t in α i..α (i+1), effectiveSuffixDose μ Z (N+i) t - 1/(T-t) := by
  obtain ⟨N,α,hMono,hα,hcold⟩ := nonextendible_firstEffectiveUnitHits hμ hμ1 ha hZ hNo
  let debt := fun i => ∫ t in α i..α (i+1), effectiveSuffixDose μ Z (N+i) t - 1/(T-t)
  have hδ : 0 < T-a := sub_pos.mpr ha.2
  have hdebt : Tendsto debt atTop atTop := by
    refine tendsto_atTop.2 (fun H => ?_)
    obtain ⟨J,hJ⟩ := proper_uniform_square_tail (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
      continuousOn_const (div_pos (Real.exp_pos (-2*H)) (sq_pos_of_pos hδ))
    refine eventually_atTop.2 ⟨J,fun i hi => ?_⟩
    have hseed : properConeTail μ T Z a (N+i+1) ≤ Real.exp (-2*H) := by
      unfold properConeTail
      rw [mul_comm]
      apply (le_div_iff₀ (sq_pos_of_pos hδ)).1
      exact (frozenTailEnergy_le_critical_tail hμ.le hμ1.le _ _).trans
        (hJ (N+i+1) (by omega) 0 ⟨le_rfl,le_rfl⟩).le
    have hBefore := (firstEffectiveUnitHit_cold hμ hμ1.le ha.1 hZ (N+i) (hα i)
      (α i) ⟨(hα i).1.1,le_rfl⟩).trans hseed
    have hnext := hα (i+1)
    have hraw : 1 ≤ (T-α (i+1))*|Z (α (i+1)) (N+i+1)| := by
      have h := effectiveUnitLevel_le_raw hμ.le hμ1.le hnext.1.2.le Z (N+(i+1))
      rw [hnext.2.1,←Nat.add_assoc] at h
      exact h
    have hs : 1 ≤ ((T-α (i+1))*|Z (α (i+1)) (N+i+1)|)^2 := by
      simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hraw 2)
    rw [mul_pow,sq_abs] at hs
    have hAfter : 1 ≤ properConeTail μ T Z (α (i+1)) (N+i+1) :=
      hs.trans (mul_le_mul_of_nonneg_left
        (square_coord_le_normalized_suffix hμ.le hμ1.le _ _) (sq_nonneg _))
    exact terminal_normalized_effective_window_debt hμ hμ1.le hZ
      (ha.1.trans (hα i).1.1) (hMono.monotone (Nat.le_succ i)) hnext.1.2
      (N+i) hBefore hAfter
  let clock := fun i => -Real.log (T-α i)
  let B := -Real.log (Real.sqrt μ)
  let A := (N:ℝ)*B+Real.log ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  have hclock : Monotone clock := by
    intro i k hik
    exact neg_le_neg (Real.log_le_log (sub_pos.mpr (hα k).1.2)
      (sub_le_sub_left (hMono.monotone hik) T))
  have hlin (i : ℕ) : clock i ≤ A+B*(i:ℝ) := by
    have hh := effective_unit_hit_log_clock_le_linear hμ hμ1.le hZ
      ⟨ha.1.trans (hα i).1.1,(hα i).1.2⟩ (N+i) (hα i).2.1.ge
    dsimp [clock,A,B]
    push_cast at hh
    linarith only [hh]
  refine ⟨N,α,hMono,firstEffectiveUnitHits_tendsto_terminal hμ.le hμ1.le ha hZ hα,
    hα,hcold,hdebt,?_⟩
  intro K J
  obtain ⟨i,hi,hh⟩ := cofinal_high_average_of_linear_clock hclock hlin hdebt K J
  exact ⟨i,hi,by simpa only [clock, neg_sub_neg, debt] using hh⟩

/-- Strong physical convergence makes the physical-scale rate vanish
at the ordered unit hits. Their remaining time is asymptotically much
larger than the physical geometric time scale of their shell. -/
theorem first_effective_hits_physical_clock_slack {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {N : ℕ} {α : ℕ → ℝ}
    (hα : ∀ i, FirstEffectiveUnitHit μ a T Z (N+i) (α i)) :
    Tendsto (fun i => (Real.sqrt μ)^(N+i)/(T-α i)) atTop (𝓝 0) := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  obtain ⟨W,hW,_⟩ := exists_strong_physical_terminal_trace hμ hμ1 (ha.1.trans_lt ha.2) hZ
  have htA := firstEffectiveUnitHits_tendsto_terminal hμ.le hμ1.le ha hZ hα
  have hdom (i : ℕ) : α i ∈ Ico 0 T := ⟨ha.1.trans (hα i).1.1,(hα i).1.2⟩
  have hα' : Tendsto α atTop (𝓝[Ico 0 T] T) :=
    tendsto_nhdsWithin_iff.2 ⟨htA, Eventually.of_forall hdom⟩
  let P := fun i => terminalPhysicalScale μ hμ1.le (Z (α i))
  have hP : Tendsto P atTop (𝓝 W) := hW.comp hα'
  have hPn : Tendsto (fun i => ‖P i-W‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using tendsto_norm.comp (hP.sub_const W)
  have habs : Tendsto (fun j => |W j|) atTop (𝓝 0) := by
    have hs : Tendsto (Real.sqrt ∘ fun j : ℕ => (W j)^2) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (summable_sq W).tendsto_atTop_zero
    rw [Real.sqrt_zero] at hs
    exact hs.congr (fun j => Real.sqrt_sq_eq_abs (W j))
  have hAdd : Tendsto (fun i : ℕ => N+i) atTop atTop := tendsto_atTop.2 fun b =>
    eventually_atTop.2 ⟨b,fun i hi => hi.trans (Nat.le_add_left _ _)⟩
  refine squeeze_zero (fun i => div_nonneg (pow_nonneg hr.le _) (sub_nonneg.mpr (hdom i).2.le))
    (g := fun i => ‖P i-W‖+|W (N+i)|) (fun i => ?_)
    (by simpa only [zero_add] using hPn.add (habs.comp hAdd))
  have hA : 0 < T-α i := sub_pos.mpr (hdom i).2
  have hhit := effectiveUnitLevel_le_raw hμ.le hμ1.le (hdom i).2.le Z (N+i)
  rw [(hα i).2.1] at hhit
  have hc : r^(N+i)/(T-α i) ≤ |P i (N+i)| := by
    apply (div_le_iff₀ hA).2
    have hh := mul_le_mul_of_nonneg_left hhit (pow_nonneg hr.le (N+i))
    rw [mul_one] at hh
    dsimp [P,r]
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr.le _)]
    nlinarith only [hh]
  have hcoord : |(P i-W) (N+i)| ≤ ‖P i-W‖ := abs_apply_le _ _
  have htri := abs_add_le ((P i-W) (N+i)) (W (N+i))
  have he : (P i-W) (N+i) + W (N+i) = P i (N+i) := by
    simp
  rw [he] at htri
  exact hc.trans (htri.trans (add_le_add_right hcoord _))

end Obukhov
