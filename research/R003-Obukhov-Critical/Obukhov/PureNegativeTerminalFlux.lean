import Obukhov.PositiveTerminalTrace
import Obukhov.TerminalDefectFlux
import Mathlib.Topology.Order.Monotone

/-! All physical energy defect is recovered by pure negative flux. -/
open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

private lemma pureNegative_cont {μ T s : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hs : s < T) : ContinuousOn Z (Icc 0 s) := by
  intro t ht
  exact ((hZ t ⟨ht.1,ht.2.trans_lt hs⟩).mono
    (fun _ ht' => ⟨ht'.1,ht'.2.trans_lt hs⟩)).continuousWithinAt

private lemma terminalIntegral_exists_of_bounded {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} {C : ℝ}
    (hc : ∀ t ∈ Ico 0 T, ContinuousOn g (Icc 0 t))
    (h0 : ∀ t ∈ Ico 0 T, 0 ≤ g t)
    (hB : ∀ t ∈ Ico 0 T, (∫ a in 0..t, g a) ≤ C) :
    ∃ x : ℝ, Tendsto (fun t => ∫ a in 0..t, g a) (𝓝[Ico 0 T] T) (𝓝 x) := by
  let G := fun t => ∫ a in 0..max t 0, g a
  have hm : ∀ t ∈ Iio T, max t 0 ∈ Ico 0 T := fun t ht =>
    ⟨le_max_right _ _,max_lt_iff.mpr ⟨ht,hT⟩⟩
  have hG : MonotoneOn G (Iio T) := by
    intro s hs t ht hst
    apply intervalIntegral.integral_mono_interval le_rfl (le_max_right s 0)
      (max_le_max_right 0 hst) ?_ ((hc _ (hm t ht)).intervalIntegrable_of_Icc (le_max_right _ _))
    refine (ae_restrict_mem measurableSet_Ioc).mono (fun a ha => ?_)
    exact h0 a ⟨ha.1.le,ha.2.trans_lt (hm t ht).2⟩
  have hGb : BddAbove (G '' (Iio T)) := ⟨C, by
    rintro _ ⟨t,ht,rfl⟩
    exact hB _ (hm t ht)⟩
  refine ⟨sSup (Set.image G (Iio T)), ?_⟩
  have ht := hG.tendsto_nhdsLT hGb
  rw [← nhdsWithin_Ico_eq_nhdsLT hT] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)] with t ht
  simp only [G,max_eq_left ht.1]

private lemma positivePhysical_norm_le {z : L2} : ‖terminalPositive z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq' (norm_nonneg _)
  simp only [norm_sq_eq_tsum]
  apply (summable_sq (terminalPositive z)).tsum_le_tsum _ (summable_sq z)
  intro k
  rw [terminalPositive_apply, ← sq_abs (z k)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2

private lemma terminalPositive_flux_gain_budget {μ T s : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T) (n : ℕ) :
    (∫ a in 0..s, positivePhysicalFlux μ (Z a) n) +
      (∑ k ∈ Finset.range (n+1), ∫ a in 0..s, positivePhysicalGain μ (Z a) k) ≤
      ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 := by
  have h := positivePhysical_prefix_balance hμ0 hμ1 hZ le_rfl hs.1 hs.2 n
  rw [intervalIntegral.integral_finset_sum (fun i _ =>
    (continuousOn_positivePhysicalGain (μ := μ) (pureNegative_cont hZ hs.2) i).intervalIntegrable_of_Icc hs.1)] at h
  rw [←h]
  have h0 : 0 ≤ ∑ k ∈ Finset.range (n+1), (terminalPositive (terminalPhysicalScale μ hμ1 (Z 0)) k)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp := (summable_sq (terminalPositive (terminalPhysicalScale μ hμ1 (Z s)))).sum_le_tsum
    (Finset.range (n+1)) (fun _ _ => sq_nonneg _)
  rw [← norm_sq_eq_tsum] at hp
  exact (sub_le_self _ h0).trans (hp.trans (by
    rw [← terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ hs]
    exact pow_le_pow_left₀ (norm_nonneg _) positivePhysical_norm_le 2))

theorem terminalPositive_flux_gain_limits {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) :
    ∃ B G : ℕ → ℝ,
      (∀ n, Tendsto (fun s => ∫ a in 0..s, positivePhysicalFlux μ (Z a) n)
        (𝓝[Ico 0 T] T) (𝓝 (B n))) ∧
      (∀ n, Tendsto (fun s => ∫ a in 0..s, positivePhysicalGain μ (Z a) n)
        (𝓝[Ico 0 T] T) (𝓝 (G n))) := by
  let C := ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2
  have hf (s : ℝ) (hs : s ∈ Ico 0 T) (n : ℕ) :
      0 ≤ ∫ a in 0..s, positivePhysicalFlux μ (Z a) n :=
    intervalIntegral.integral_nonneg hs.1 (fun _ _ => positivePhysicalFlux_nonneg hμ0 _ _)
  have hg (s : ℝ) (hs : s ∈ Ico 0 T) (n : ℕ) :
      0 ≤ ∫ a in 0..s, positivePhysicalGain μ (Z a) n :=
    intervalIntegral.integral_nonneg hs.1 (fun _ _ => positivePhysicalGain_nonneg hμ0 _ _)
  have hB (n : ℕ) := terminalIntegral_exists_of_bounded hT
    (C := C) (g := fun s => positivePhysicalFlux μ (Z s) n)
    (fun _ hs => continuousOn_positivePhysicalFlux (pureNegative_cont hZ hs.2) n)
    (fun _ _ => positivePhysicalFlux_nonneg hμ0 _ _)
    (fun s hs => (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hg s hs i))).trans
      (terminalPositive_flux_gain_budget hμ0 hμ1 hZ hs n))
  have hG (n : ℕ) := terminalIntegral_exists_of_bounded hT
    (C := C) (g := fun s => positivePhysicalGain μ (Z s) n)
    (fun _ hs => continuousOn_positivePhysicalGain (pureNegative_cont hZ hs.2) n)
    (fun _ _ => positivePhysicalGain_nonneg hμ0 _ _)
    (fun s hs => (Finset.single_le_sum (fun i _ => hg s hs i) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      ((le_add_of_nonneg_left (hf s hs n)).trans (terminalPositive_flux_gain_budget hμ0 hμ1 hZ hs n)))
  choose B hB using hB
  choose G hG using hG
  exact ⟨B,G,hB,hG⟩


/-- The mixed-sign terminal production is summable, and the purely positive
terminal boundary flux vanishes in the remote shells. -/
theorem terminalPositive_gain_summable_flux_null {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) {B G : ℕ → ℝ}
    (hB : ∀ n, Tendsto (fun s => ∫ a in 0..s, positivePhysicalFlux μ (Z a) n)
      (𝓝[Ico 0 T] T) (𝓝 (B n)))
    (hG : ∀ n, Tendsto (fun s => ∫ a in 0..s, positivePhysicalGain μ (Z a) n)
      (𝓝[Ico 0 T] T) (𝓝 (G n))) :
    Summable G ∧ Tendsto B atTop (𝓝 0) := by
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  have hb0 (n : ℕ) : 0 ≤ B n := ge_of_tendsto (hB n) (he.mono fun _ ht =>
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => positivePhysicalFlux_nonneg hμ0 _ _))
  have hg0 (n : ℕ) : 0 ≤ G n := ge_of_tendsto (hG n) (he.mono fun _ ht =>
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => positivePhysicalGain_nonneg hμ0 _ _))
  constructor
  · apply summable_of_sum_range_le hg0 (c := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2)
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have hlim := (hB n).add (tendsto_finset_sum (Finset.range (n+1)) (fun k _ => hG k))
      have hh := le_of_tendsto hlim (he.mono fun _ ht =>
        terminalPositive_flux_gain_budget hμ0 hμ1.le hZ ht n)
      exact (le_add_of_nonneg_left (hb0 n)).trans hh
  · let P := fun s => terminalPositive (terminalPhysicalScale μ hμ1.le (Z s))
    let p := fun (z : L2) (n : ℕ) => ∑ k ∈ Finset.range (n+1), (z k)^2
    have hp (z : L2) : Tendsto (p z) atTop (𝓝 (‖z‖^2)) := by
      rw [norm_sq_eq_tsum]
      exact (summable_sq z).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hf (s : ℝ) (hs : s ∈ Ico 0 T) (n : ℕ) :
        B n ≤ p (terminalPositive W) n - p (P s) n + ∫ a in 0..s, positivePhysicalFlux μ (Z a) n := by
      have hl : ∀ᶠ t in l, s < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2)
      have hwlim : Tendsto (fun t => p (P t) n) l (𝓝 (p (terminalPositive W) n)) := by
        apply tendsto_finset_sum
        intro k _
        simpa only [P,terminalPositive_apply] using ((hW k).max
          (tendsto_const_nhds (x := (0:ℝ)))).pow 2
      apply le_of_tendsto_of_tendsto (hB n) ((hwlim.sub_const _).add_const _)
      filter_upwards [he,hl] with t ht hst
      have hbal := positivePhysical_prefix_balance hμ0 hμ1.le hZ hs.1 hst.le ht.2 n
      have hgain : 0 ≤ ∫ a in s..t, ∑ k ∈ Finset.range (n+1), positivePhysicalGain μ (Z a) k :=
        intervalIntegral.integral_nonneg hst.le (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => positivePhysicalGain_nonneg hμ0 _ _))
      have hcont := continuousOn_positivePhysicalFlux (μ := μ) (pureNegative_cont hZ ht.2) n
      have hfs := (hcont.mono (Icc_subset_Icc le_rfl hst.le)).intervalIntegrable_of_Icc
        (μ := volume) hs.1
      have hft := (hcont.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc
        (μ := volume) hst.le
      have hadd := intervalIntegral.integral_add_adjacent_intervals hfs hft
      change p (P t) n - p (P s) n = _ + _ at hbal
      linarith
    apply tendsto_order.2
    constructor
    · intro x hx
      exact Eventually.of_forall fun n => hx.trans_le (hb0 n)
    · intro x hx
      have hlim := ((terminalPositive_tendsto hμ0 hμ1 hT hZ hW).norm.pow 2).const_sub
        (‖terminalPositive W‖^2)
      rw [sub_self] at hlim
      obtain ⟨s,hs,hsmall⟩ := (he.and (hlim.eventually (Iio_mem_nhds hx))).exists
      have hnn := ((hp (terminalPositive W)).sub (hp (P s))).add
        (positivePhysicalFlux_proper_tendsto_zero hμ0 hμ1 hZ hs)
      rw [add_zero] at hnn
      filter_upwards [hnn.eventually (Iio_mem_nhds hsmall)] with n hn
      exact (hf s hs n).trans_lt hn


/-- Forward flux across a bond with both shells negative, counted positively. -/
def pureNegativePhysicalFlux (μ : ℝ) (z : L2) (n : ℕ) : ℝ :=
  2*μ^(n+1)*negPart z n*(negPart z (n+1))^2

private def MN (μ : ℝ) (z : L2) (n : ℕ) : ℝ :=
  2*μ^(n+1)*negPart z n*(max (z (n+1)) 0)^2

private def PA (μ : ℝ) (z : L2) (n : ℕ) : ℝ :=
  2*μ^(n+1)*max (z n) 0*(z (n+1))^2

private lemma sign_split_flux (μ : ℝ) (z : L2) (n : ℕ) :
    μ^(n+1)*(-2*(z n*(z (n+1))^2)) =
      pureNegativePhysicalFlux μ z n + MN μ z n - PA μ z n := by
  have h (x : ℝ) : x = max x 0 - max (-x) 0 ∧
      x^2 = (max x 0)^2+(max (-x) 0)^2 := by
    rcases le_total 0 x with hx|hx
    · simp [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
  unfold pureNegativePhysicalFlux MN PA negPart
  linear_combination (-2*μ^(n+1)*(z (n+1))^2)*(h (z n)).1 +
    (2*μ^(n+1)*max (-z n) 0)*(h (z (n+1))).2

private lemma MN_le_gain {μ : ℝ} (hμ : 0 ≤ μ) (z : L2) (n : ℕ) :
    MN μ z n ≤ positivePhysicalGain μ z (n+1) := by
  rw [positivePhysicalGain_formula]
  simp only [prev_succ]
  apply le_add_of_nonneg_right
  positivity

private lemma PA_le_gain_flux {μ : ℝ} (hμ : 0 ≤ μ) (z : L2) (n : ℕ) :
    PA μ z n ≤ positivePhysicalFlux μ z n + positivePhysicalGain μ z n := by
  rw [PA,positivePhysicalGain_formula,positivePhysicalFlux_formula]
  rcases le_total 0 (z (n+1)) with hg|hg
  · simp only [negPart,max_eq_left hg,max_eq_right (neg_nonpos.mpr hg),zero_pow (by omega : (2:ℕ) ≠ 0),mul_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [negPart,max_eq_right hg,max_eq_left (neg_nonneg.mpr hg),zero_pow (by omega : (2:ℕ) ≠ 0),mul_zero,zero_add,neg_sq]
    exact le_add_of_nonneg_left (by positivity)

private lemma pos_cont_of_coord {S : Set ℝ} {Z : ℝ → L2} (h : ContinuousOn Z S) (n : ℕ) :
    ContinuousOn (fun t => max (Z t n) 0) S :=
  (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn
    ((coord n).continuous.comp_continuousOn h)

private lemma neg_cont_of_coord {S : Set ℝ} {Z : ℝ → L2} (h : ContinuousOn Z S) (n : ℕ) :
    ContinuousOn (fun t => negPart (Z t) n) S :=
  (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn
    ((coord n).continuous.comp_continuousOn h).neg

private lemma MN_cont {μ : ℝ} {S : Set ℝ} {Z : ℝ → L2}
    (h : ContinuousOn Z S) (n : ℕ) : ContinuousOn (fun t => MN μ (Z t) n) S :=
  (continuousOn_const.mul (neg_cont_of_coord h n)).mul ((pos_cont_of_coord h (n+1)).pow 2)

private lemma PA_cont {μ : ℝ} {S : Set ℝ} {Z : ℝ → L2}
    (h : ContinuousOn Z S) (n : ℕ) : ContinuousOn (fun t => PA μ (Z t) n) S :=
  (continuousOn_const.mul (pos_cont_of_coord h n)).mul
    (((coord (n+1)).continuous.comp_continuousOn h).pow 2)

private lemma N_cont {μ : ℝ} {S : Set ℝ} {Z : ℝ → L2}
    (h : ContinuousOn Z S) (n : ℕ) : ContinuousOn (fun t => pureNegativePhysicalFlux μ (Z t) n) S :=
  (continuousOn_const.mul (neg_cont_of_coord h n)).mul ((neg_cont_of_coord h (n+1)).pow 2)

private lemma gain_integral_nonneg {μ T s : ℝ} (hμ0 : 0 ≤ μ) {Z : ℝ → L2}
    (hs : s ∈ Ico 0 T) (i : ℕ) : 0 ≤ ∫ a in 0..s, positivePhysicalGain μ (Z a) i :=
  intervalIntegral.integral_nonneg hs.1 (fun _ _ => positivePhysicalGain_nonneg hμ0 _ _)

private lemma compare_MN_integral {μ T s : ℝ} (hμ0 : 0 ≤ μ) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T) (n : ℕ) :
    (∫ a in 0..s, MN μ (Z a) n) ≤ ∫ a in 0..s, positivePhysicalGain μ (Z a) (n+1) :=
  intervalIntegral.integral_mono_on hs.1
    ((MN_cont (pureNegative_cont hZ hs.2) n).intervalIntegrable_of_Icc hs.1)
    ((continuousOn_positivePhysicalGain (pureNegative_cont hZ hs.2) (n+1)).intervalIntegrable_of_Icc hs.1)
    (fun _ _ => MN_le_gain hμ0 _ _)

private lemma compare_PA_integral {μ T s : ℝ} (hμ0 : 0 ≤ μ) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T) (n : ℕ) :
    (∫ a in 0..s, PA μ (Z a) n) ≤
      (∫ a in 0..s, positivePhysicalFlux μ (Z a) n) + ∫ a in 0..s, positivePhysicalGain μ (Z a) n := by
  have hc := pureNegative_cont hZ hs.2
  have hb := (continuousOn_positivePhysicalFlux (μ := μ) hc n).intervalIntegrable_of_Icc
    (μ := volume) hs.1
  have hg := (continuousOn_positivePhysicalGain (μ := μ) hc n).intervalIntegrable_of_Icc
    (μ := volume) hs.1
  rw [← intervalIntegral.integral_add hb hg]
  exact intervalIntegral.integral_mono_on hs.1 ((PA_cont hc n).intervalIntegrable_of_Icc hs.1)
    (hb.add hg) (fun _ _ => PA_le_gain_flux hμ0 _ _)

private lemma integrated_split {μ T s : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T) (n : ℕ) :
    (∫ a in 0..s, pureNegativePhysicalFlux μ (Z a) n) =
      μ^(n+1)*(∫ a in 0..s, -2*(Z a n*(Z a (n+1))^2)) -
        (∫ a in 0..s, MN μ (Z a) n) + ∫ a in 0..s, PA μ (Z a) n := by
  have hc := pureNegative_cont hZ hs.2
  have hx := (N_cont (μ := μ) hc n).intervalIntegrable_of_Icc (μ := volume) hs.1
  have ha := (MN_cont (μ := μ) hc n).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hb := (PA_cont (μ := μ) hc n).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hh : μ^(n+1)*(∫ a in 0..s, -2*(Z a n*(Z a (n+1))^2)) =
      ((∫ a in 0..s, pureNegativePhysicalFlux μ (Z a) n) +
        ∫ a in 0..s, MN μ (Z a) n) - ∫ a in 0..s, PA μ (Z a) n := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hx ha,
      ← intervalIntegral.integral_sub (hx.add ha) hb]
    exact intervalIntegral.integral_congr (fun a _ => sign_split_flux μ (Z a) n)
  linarith

/-- The double limit of the integrated pure-negative bond flux equals the
physical energy defect. Both mixed terms and the positive bond flux vanish
at high shell index. -/
theorem pureNegative_terminal_flux_recovers_physical_defect {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) :
    ∃ N : ℕ → ℝ,
      (∀ n, Tendsto (fun s => ∫ a in 0..s, pureNegativePhysicalFlux μ (Z a) n)
        (𝓝[Ico 0 T] T) (𝓝 (N n))) ∧
      Tendsto N atTop (𝓝 (‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2)) := by
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  obtain ⟨S,hS,hSlim⟩ := terminal_flux_recovers_physical_defect hμ0 hμ1.le hZ hW
  obtain ⟨B,G,hB,hG⟩ := terminalPositive_flux_gain_limits hμ0.le hμ1.le hT hZ
  obtain ⟨hGsum,hBlim⟩ := terminalPositive_gain_summable_flux_null hμ0.le hμ1 hT hZ hW hB hG
  let C := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2
  have ha (n : ℕ) := terminalIntegral_exists_of_bounded hT (C := C)
    (g := fun s => MN μ (Z s) n)
    (fun _ hs => MN_cont (pureNegative_cont hZ hs.2) n)
    (fun _ _ => by unfold MN negPart; positivity)
    (fun s hs => (compare_MN_integral hμ0.le hZ hs n).trans
      ((Finset.single_le_sum (fun i _ => gain_integral_nonneg hμ0.le hs i)
        (Finset.mem_range.mpr (Nat.lt_succ_self (n+1)))).trans
        ((le_add_of_nonneg_left (intervalIntegral.integral_nonneg hs.1
          (fun _ _ => positivePhysicalFlux_nonneg hμ0.le _ (n+1)))).trans
          (terminalPositive_flux_gain_budget hμ0.le hμ1.le hZ hs (n+1)))))
  have hb (n : ℕ) := terminalIntegral_exists_of_bounded hT (C := C)
    (g := fun s => PA μ (Z s) n)
    (fun _ hs => PA_cont (pureNegative_cont hZ hs.2) n)
    (fun _ _ => by unfold PA; positivity)
    (fun s hs => (compare_PA_integral hμ0.le hZ hs n).trans
      ((add_le_add_left
        (Finset.single_le_sum (fun i _ => gain_integral_nonneg hμ0.le hs i)
          (Finset.mem_range.mpr (Nat.lt_succ_self n))) _).trans
        (terminalPositive_flux_gain_budget hμ0.le hμ1.le hZ hs n)))
  choose A hA using ha
  choose D hD using hb
  have hAlim : Tendsto A atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ge_of_tendsto (hA n) (he.mono fun _ ht =>
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => by unfold MN negPart; positivity)))
      (g := fun n => G (n+1))
    · intro n
      exact le_of_tendsto_of_tendsto (hA n) (hG (n+1))
        (he.mono fun _ ht => compare_MN_integral hμ0.le hZ ht n)
    · exact hGsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hDlim : Tendsto D atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ge_of_tendsto (hD n) (he.mono fun _ ht =>
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => by unfold PA; positivity)))
      (g := fun n => B n + G n)
    · intro n
      exact le_of_tendsto_of_tendsto (hD n) ((hB n).add (hG n))
        (he.mono fun _ ht => compare_PA_integral hμ0.le hZ ht n)
    · simpa only [add_zero] using hBlim.add hGsum.tendsto_atTop_zero
  refine ⟨fun n => S n - A n + D n, fun n => ?_, ?_⟩
  · exact (((hS n).sub (hA n)).add (hD n)).congr'
      (he.mono fun _ ht => (integrated_split hZ ht n).symm)
  · simpa only [sub_zero,add_zero] using (hSlim.sub hAlim).add hDlim


/-- Finite total pure-negative transport, uniformly over proper times and
finite prefixes, suffices for physical energy continuity at the endpoint. -/
theorem terminal_no_defect_of_finite_pureNegative_transfer {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) (C : ℝ)
    (hC : ∀ s ∈ Ico 0 T, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, ∫ a in 0..s, pureNegativePhysicalFlux μ (Z a) k) ≤ C) :
    ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ := by
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  obtain ⟨N,hN,hlim⟩ := pureNegative_terminal_flux_recovers_physical_defect hμ0 hμ1 hT hZ hW
  have h0 (n : ℕ) : 0 ≤ N n := ge_of_tendsto (hN n) (he.mono fun _ ht =>
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => by unfold pureNegativePhysicalFlux negPart; positivity))
  have hsum : Summable N := summable_of_sum_range_le h0 (c := C) fun n =>
    le_of_tendsto (tendsto_finset_sum (Finset.range n) (fun k _ => hN k))
      (he.mono fun _ hs => hC _ hs n)
  have hd := tendsto_nhds_unique hlim hsum.tendsto_atTop_zero
  nlinarith [norm_nonneg W,norm_nonneg (terminalPhysicalScale μ hμ1.le (Z 0))]

end Obukhov
