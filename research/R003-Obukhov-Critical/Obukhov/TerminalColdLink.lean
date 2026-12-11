import Obukhov.PermanentNegativeSuffix
import Obukhov.TerminalDefectFlux
import Obukhov.TerminalLateExposure

open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

/-- Normalized physical suffix of a (physically scaled) terminal trace. -/
def terminalNormalizedSuffix (μ : ℝ) (W : L2) (j : ℕ) : ℝ :=
  (‖W‖^2 - ∑ i ∈ Finset.range j, (W i)^2)/μ^j

theorem terminalNormalizedSuffix_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (W : L2) (j : ℕ) :
    0 ≤ terminalNormalizedSuffix μ W j := by
  apply div_nonneg _ (pow_nonneg hμ _)
  apply sub_nonneg.mpr
  rw [norm_sq_eq_tsum]
  exact (summable_sq W).sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem terminalNormalizedSuffix_eq_tsum (μ : ℝ) (W : L2) (j : ℕ) :
    terminalNormalizedSuffix μ W j = (∑' n : ℕ, (W (j+n))^2)/μ^j := by
  unfold terminalNormalizedSuffix
  rw [norm_sq_eq_tsum]
  have hs := (summable_sq W).sum_add_tsum_nat_add j
  rw [show (∑' n : ℕ, (W (j+n))^2) = ∑' n : ℕ, (W (n+j))^2 by
    congr 1
    funext n
    rw [Nat.add_comm]]
  congr 1
  linarith only [hs]

/-- With zero defect, the proper-time normalized suffix converges to the
normalized suffix of the physical coordinate trace. -/
theorem frozenTailEnergy_tendsto_terminalNormalizedSuffix {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {W : L2} (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖) (k : ℕ) :
    Tendsto (fun t => frozenTailEnergy μ (k+1) (Z t))
      (𝓝[Ico 0 T] T) (𝓝 (terminalNormalizedSuffix μ W (k+1))) := by
  have hh := (terminal_physical_tail_limit hμ.le hμ1 hZ hW k).div_const (μ^(k+1))
  rw [← hN] at hh
  refine hh.congr (fun t => ?_)
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hμ.ne')

/-- A nonpositive terminal boundary forces its successor suffix to be
nondecreasing throughout proper time, and bounded by its terminal value. -/
theorem frozenTailEnergy_le_terminalNormalizedSuffix_of_boundary_nonpos {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    {W : L2} (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖) (k : ℕ)
    (hneg : W (k+2) ≤ 0) {s : ℝ} (hs : s ∈ Ico 0 T) :
    frozenTailEnergy μ (k+3) (Z s) ≤ terminalNormalizedSuffix μ W (k+3) := by
  have hq : 0 < (Real.sqrt μ)^(k+2) := pow_pos (Real.sqrt_pos.mpr hμ) _
  have hraw : Tendsto (fun t => Z t (k+2)) (𝓝[Ico 0 T] T)
      (𝓝 (W (k+2)/((Real.sqrt μ)^(k+2)))) := by
    refine ((hW (k+2)).div_const _).congr (fun t => ?_)
    rw [terminalPhysicalScale_apply,mul_div_cancel_left₀ _ hq.ne']
  have hneg' (t : ℝ) (ht : t ∈ Ico 0 T) : Z t (k+2) ≤ 0 := by
    by_contra! hf
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hneg hq.le)
      (terminal_coordinate_pos_of_proper_pos hμ hμ1 hT hZ k hraw ht hf)
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hmem : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico s T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ←nhdsWithin_Ico_eq_nhdsLT hs.2]
    exact eventually_mem_nhdsWithin
  apply ge_of_tendsto (frozenTailEnergy_tendsto_terminalNormalizedSuffix hμ hμ1 hZ hW hN (k+2))
  apply hmem.mono
  intro t ht
  have hh := frozenTailEnergy_sub_eq_integral hμ.le hμ1 hZ hs.1 ht.1 ht.2 (k+2)
  have hi : 0 ≤ ∫ a in s..t, -2*(Z a (k+2)*(Z a (k+3))^2) :=
    intervalIntegral.integral_nonneg ht.1 (fun a ha =>
      mul_nonneg_of_nonpos_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg
        (hneg' a ⟨hs.1.trans ha.1,ha.2.trans_lt ht.2⟩) (sq_nonneg _)))
  linarith

/-- With zero defect, a nonpositive site two shells behind gives an
endpoint Grönwall bound controlled by the intervening terminal suffix. -/
theorem terminalNormalizedSuffix_le_of_two_back_nonpos {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    {W : L2} (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖) (k : ℕ)
    (hneg : W (k+2) ≤ 0) {s : ℝ} (hs : s ∈ Ico 0 T) :
    terminalNormalizedSuffix μ W (k+4) ≤ frozenTailEnergy μ (k+4) (Z s) *
      Real.exp (2*(T-s)*Real.sqrt (terminalNormalizedSuffix μ W (k+3))) := by
  let E := terminalNormalizedSuffix μ W (k+3)
  have hE0 : 0 ≤ E := terminalNormalizedSuffix_nonneg hμ.le W (k+3)
  have hsite (t : ℝ) (ht : t ∈ Ico 0 T) : negPart (Z t) (k+3) ≤ Real.sqrt E := by
    have hb := frozenTailEnergy_le_terminalNormalizedSuffix_of_boundary_nonpos hμ hμ1 hT hZ hW hN k hneg ht
    have hsum : Summable (fun n : ℕ => μ^n*(Z t (k+3+n))^2) := by
      have hs' : Summable (fun n : ℕ => (Z t (k+3+n))^2) := by
        simpa only [Nat.add_comm (k+3)] using (summable_nat_add_iff (k+3)).2 (summable_sq (Z t))
      exact Summable.of_nonneg_of_le
        (fun n => mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))
        (fun _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hμ.le hμ1)) hs'
    have hz : (Z t (k+3))^2 ≤ frozenTailEnergy μ (k+3) (Z t) := by
      simpa [frozenTailEnergy] using hsum.le_tsum 0 (fun _ _ => by positivity)
    unfold negPart
    apply max_le _ (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
    rw [neg_sq,Real.sq_sqrt hE0]
    exact hz.trans hb
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hmem : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico s T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ←nhdsWithin_Ico_eq_nhdsLT hs.2]
    exact eventually_mem_nhdsWithin
  apply le_of_tendsto (frozenTailEnergy_tendsto_terminalNormalizedSuffix hμ hμ1 hZ hW hN (k+3))
  apply hmem.mono
  intro t ht
  have hc : ContinuousOn Z (Icc s t) := fun a ha =>
    ((hZ a ⟨hs.1.trans ha.1,ha.2.trans_lt ht.2⟩).mono (fun _ h =>
      ⟨hs.1.trans h.1,h.2.trans_lt ht.2⟩)).continuousWithinAt
  have hn : ContinuousOn (fun a => negPart (Z a) (k+3)) (Icc s t) :=
    (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn
      (((coord (k+3)).continuous.comp_continuousOn hc).neg)
  have hh := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (hn.intervalIntegrable_of_Icc ht.1)
    (continuous_const.intervalIntegrable s t : IntervalIntegrable (fun _ => Real.sqrt E) volume s t)
    (fun a ha => hsite a ⟨hs.1.trans ha.1,ha.2.trans_lt ht.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  refine (frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ hs.1 ht.1 ht.2 (k+3)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (tsum_nonneg fun _ => by positivity)
  apply Real.exp_le_exp.mpr
  have hab := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2.le s) (Real.sqrt_nonneg E)
  linarith only [hab,hh]


/-- Every sufficiently remote upward crossing of a fixed positive normalized
suffix threshold has a strictly positive terminal shell two places behind. -/
theorem eventually_terminal_upcross_has_positive_two_back {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    {W : L2} (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ k : ℕ in atTop, terminalNormalizedSuffix μ W (k+3) ≤ L →
      L ≤ terminalNormalizedSuffix μ W (k+4) → 0 < W (k+2) := by
  have ht0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  let e := Real.exp (2*T*Real.sqrt L)
  have he : 0 < e := Real.exp_pos _
  let f := fun n : ℕ => (Z 0 n)^2
  have hf : Summable f := summable_sq (Z 0)
  have hh := (tendsto_const_nhds (x := ∑' i, f i)).sub
    (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 4))
  rw [sub_self] at hh
  have htail : Tendsto (fun k => ∑' n, f (k+4+n)) atTop (𝓝 0) := by
    refine hh.congr (fun k => ?_)
    have hs := hf.sum_add_tsum_nat_add (k+4)
    change (∑' i, f i) - (∑ i ∈ Finset.range (k+4), f i) = _
    rw [show (∑' n, f (k+4+n)) = (∑' n, f (n+(k+4))) by
      congr 1
      funext n
      rw [Nat.add_comm]]
    linarith only [hs]
  filter_upwards [htail.eventually (Iio_mem_nhds (div_pos hL he))] with k hk hprev hnext
  by_contra! hsign
  have hE := terminalNormalizedSuffix_le_of_two_back_nonpos hμ hμ1 hT hZ hW hN k hsign ht0
  have hsmall : frozenTailEnergy μ (k+4) (Z 0) < L/e :=
    (frozenTailEnergy_le_critical_tail hμ.le hμ1 (k+4) (Z 0)).trans_lt hk
  have hExp : Real.exp (2*(T-0)*Real.sqrt (terminalNormalizedSuffix μ W (k+3))) ≤ e := by
    apply Real.exp_le_exp.mpr
    simp only [sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprev) (by positivity)
  have hE0 : 0 ≤ frozenTailEnergy μ (k+4) (Z 0) := tsum_nonneg (fun _ => by positivity)
  exact (not_lt_of_ge hnext)
    (hE.trans_lt ((mul_le_mul_of_nonneg_left hExp hE0).trans_lt ((lt_div_iff₀ he).1 hsmall)))

end Obukhov
