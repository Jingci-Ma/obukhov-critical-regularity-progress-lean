import Obukhov.Exposure

/-!
# Continuation by controlling negative-coordinate exposure

The cumulative negative part of one shell bounds the amplification of the next.
A high shell with bounded exposure therefore keeps the following small initial tail
under control. No assertion about the full critical initial-data class is made.
-/

open Filter Set
open scoped InnerProductSpace Topology NNReal

noncomputable section

namespace Obukhov

/-- The negative part of shell `k`. -/
def negPart (z : L2) (k : ℕ) : ℝ := max (-(z k)) 0

/-- Accumulated negative part, with no improper integral at the terminal time. -/
def negExposure (Z : ℝ → L2) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, negPart (Z s) k

private lemma negPart_nonneg (z : L2) (k : ℕ) : 0 ≤ negPart z k := le_max_right _ _

private lemma negPart_le_norm (z : L2) (k : ℕ) : negPart z k ≤ ‖z‖ :=
  max_le ((neg_le_abs _).trans (abs_apply_le z k)) (norm_nonneg z)

private lemma negPart_continuous {Z : ℝ → L2} (hZ : Continuous Z) (k : ℕ) :
    Continuous (fun t => negPart (Z t) k) :=
  (continuous_coord_comp hZ k).neg.max continuous_const

private lemma exposure_eq_clamp {T t : ℝ} (hT : 0 ≤ T) {Z : ℝ → L2}
    (ht : t ∈ Icc 0 T) (k : ℕ) :
    negExposure Z k t = negExposure (clampPath hT Z) k t := by
  unfold negExposure
  exact intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le ht.1] at hs
    rw [clampPath_of_mem hT Z (Icc_subset_Icc_right ht.2 hs)]

/-- Under the rescaled Obukhov equation, negative-shell growth is controlled
by the accumulated negative part of the left neighbor. -/
theorem negPart_le_exposure {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 0 ≤ T)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    negPart (Z t) (k+1) ≤ negPart (Z 0) (k+1) * Real.exp (negExposure Z k t) := by
  have hz : ContinuousOn Z (Icc 0 T) := fun s hs => (hZ s hs).continuousWithinAt
  have hc := continuous_clampPath hT hz
  let b : ℝ → ℝ := fun s => -(clampPath hT Z s k)
  have hb : Continuous b := (continuous_coord_comp hc k).neg
  have hcomp := le_mul_exp_integral (y := fun s => -(Z s (k+1)))
    (y' := fun s => -(F μ (Z s) (k+1))) (b := b) hb
    (((coord (k+1)).continuous.comp_continuousOn hz).neg)
    (fun s hs => ((hasDerivWithinAt_coord (hZ s (Ico_subset_Icc_self hs)) (k+1)).neg).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun s hs => by
      simp only [b, clampPath_of_mem hT Z (Ico_subset_Icc_self hs), F_apply, prev_succ]
      nlinarith [mul_nonneg hμ (sq_nonneg (Z s (k+1+1)))]) t ht
  have hi : (∫ s in (0 : ℝ)..t, b s) ≤ negExposure Z k t := by
    rw [exposure_eq_clamp hT ht]
    exact intervalIntegral.integral_mono_on ht.1 (hb.intervalIntegrable 0 t)
      ((negPart_continuous hc k).intervalIntegrable 0 t) (fun _ _ => le_max_left _ _)
  have ha := negPart_nonneg (Z 0) (k+1)
  apply max_le _ (mul_nonneg ha (Real.exp_pos _).le)
  exact hcomp.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) ha))

private lemma exposure_mono {T : ℝ} (hT : 0 ≤ T) {Z : ℝ → L2}
    (hc : ContinuousOn Z (Icc 0 T)) (k : ℕ) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    negExposure Z k s ≤ negExposure Z k t := by
  rw [exposure_eq_clamp hT hs, exposure_eq_clamp hT ht, negExposure, negExposure]
  have hC := negPart_continuous (continuous_clampPath hT hc) k
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
    (hC.intervalIntegrable (μ := MeasureTheory.volume) s t)
  have hPos := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hst
    (fun u _ => negPart_nonneg (clampPath hT Z u) k)
  linarith

/-- The exposure recurrence at a finite time. The second time `T` is
any upper bound on the elapsed time of the compact solution interval. -/
theorem negExposure_recurrence {μ S T : ℝ} (hμ : 0 ≤ μ) (hS : 0 ≤ S) (hST : S ≤ T)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t)
    (k : ℕ) :
    negExposure Z (k+1) S ≤ T * negPart (Z 0) (k+1) * Real.exp (negExposure Z k S) := by
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht => (hZ t ht).continuousWithinAt
  have ht : S ∈ Icc 0 S := right_mem_Icc.mpr hS
  have hi : negExposure Z (k+1) S ≤
      (negPart (Z 0) (k+1) * Real.exp (negExposure Z k S)) * S := by
    rw [exposure_eq_clamp hS ht, negExposure]
    apply integral_le_mul hS (negPart_continuous (continuous_clampPath hS hc) (k+1))
    intro t hs
    rw [clampPath_of_mem hS Z hs]
    exact (negPart_le_exposure hμ hS hZ k hs).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exposure_mono hS hc k hs ht hs.2))
        (negPart_nonneg (Z 0) (k+1)))
  calc
    _ ≤ (negPart (Z 0) (k+1) * Real.exp (negExposure Z k S)) * S := hi
    _ ≤ (negPart (Z 0) (k+1) * Real.exp (negExposure Z k S)) * T :=
      mul_le_mul_of_nonneg_left hST (mul_nonneg (negPart_nonneg _ _) (Real.exp_pos _).le)
    _ = _ := by ring

/-- An exposure bound at one shell propagates through a downstream tail
whose initial negative parts are sufficiently small. -/
theorem negExposure_propagates {μ S T C : ℝ} (hμ : 0 ≤ μ) (hS : 0 ≤ S) (hST : S ≤ T)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t)
    {K : ℕ} (hK : negExposure Z K S ≤ C)
    (hsmall : ∀ k, K < k → T * negPart (Z 0) k * Real.exp C ≤ C) :
    ∀ k, K ≤ k → negExposure Z k S ≤ C := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hK
  | succ k hk ih =>
    calc
      _ ≤ T * negPart (Z 0) (k+1) * Real.exp (negExposure Z k S) :=
        negExposure_recurrence hμ hS hST hZ k
      _ ≤ T * negPart (Z 0) (k+1) * Real.exp C :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ih)
          (mul_nonneg (hS.trans hST) (negPart_nonneg _ _))
      _ ≤ C := hsmall (k+1) (by omega)

/-- Useful on a half-open interval: restrict to any compact `[0,S]`
before invoking the exposure recurrence. -/
def IsPreterminalSolution (μ T : ℝ) (Z : ℝ → L2) : Prop :=
  ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (F μ (Z t)) (Ico 0 T) t

private lemma IsPreterminalSolution.onClosed {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hST : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1, ht.2.trans_lt hST⟩).mono
    (fun _ hs => ⟨hs.1, hs.2.trans_lt hST⟩)

private lemma runLen_le_index (z : ℕ → ℝ) (k : ℕ) : runLen z k ≤ k := by
  induction k with
  | zero => simp [runLen]
  | succ k ih =>
    by_cases h : z k < 0
    · rw [runLen_neg h]; exact Nat.succ_le_succ ih
    · rw [runLen_of_nonneg (not_lt.mp h)]; exact Nat.zero_le _

private lemma head_negPart_le {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {t : ℝ} (ht : t ∈ Ico 0 T) {K k : ℕ} (hk : k ≤ K) :
    -(Z t k) ≤ Real.sqrt (‖Z 0‖ ^ 2 / μ ^ K) := by
  have hsite := site_bound hμ.le hμ1 ht.1 (hZ.onClosed ht.2) t (right_mem_Icc.mpr ht.1) k
  have hweight : μ ^ K ≤ μ ^ runLen (Z 0) k :=
    pow_le_pow_of_le_one hμ.le hμ1 ((runLen_le_index (Z 0) k).trans hk)
  have hprod := (mul_le_mul_of_nonneg_right hweight (sq_nonneg (Z t k))).trans hsite
  apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
  have hnonneg : 0 ≤ ‖Z 0‖ ^ 2 / μ ^ K := by positivity
  rw [Real.sq_sqrt hnonneg, le_div_iff₀ (pow_pos hμ K), mul_comm]
  simpa using hprod

private lemma norm_sq_le_of_neg_bound {μ T L : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hL : 0 ≤ L)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k, -(Z t k) ≤ L) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖Z t‖ ^ 2 ≤ ‖Z 0‖ ^ 2 * Real.exp (2*L*T) := by
  have hcl := hZ.onClosed ht.2
  have hc : ContinuousOn Z (Icc 0 t) := fun s hs => (hcl s hs).continuousWithinAt
  have h := le_mul_exp (y := fun s => ‖Z s‖ ^ 2)
    (y' := fun s => 2 * ⟪Z s, F μ (Z s)⟫_ℝ) (T := t) (c := 2*L)
    ((continuous_norm.comp_continuousOn hc).pow 2)
    (fun s hs => ((hcl s (Ico_subset_Icc_self hs)).norm_sq).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (fun s hs => by
      have he := inner_F_le μ hμ hμ1 (Z s) hL (hbound s ⟨hs.1, hs.2.trans ht.2⟩)
      nlinarith) t (right_mem_Icc.mpr ht.1)
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by positivity))) (sq_nonneg _))

/-- One sufficiently high shell with bounded exposure prevents a finite-time
norm blow-up. Only proper integrals over `[0,t]`, `t<T`, are hypothesized. -/
theorem norm_bounded_of_one_exposure {μ T C : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {K : ℕ}
    (hK : ∀ t ∈ Ico 0 T, negExposure Z K t ≤ C)
    (hsmall : ∀ k, K < k → T * negPart (Z 0) k * Real.exp C ≤ C) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M := by
  let L := max (Real.sqrt (‖Z 0‖ ^ 2 / μ ^ K)) (‖Z 0‖ * Real.exp C)
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hb : ∀ t ∈ Ico 0 T, ∀ k, -(Z t k) ≤ L := by
    intro t ht k
    by_cases hk : k ≤ K
    · exact (head_negPart_le hμ hμ1 hZ ht hk).trans (le_max_left _ _)
    · have hk' : K < k := not_le.mp hk
      have h := negExposure_propagates hμ.le ht.1 ht.2.le (hZ.onClosed ht.2) (hK t ht) hsmall
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      have hj := h j (by omega)
      have hh := negPart_le_exposure hμ.le ht.1 (hZ.onClosed ht.2) j (right_mem_Icc.mpr ht.1)
      calc
        _ ≤ negPart (Z t) (j+1) := le_max_left _ _
        _ ≤ _ := hh
        _ ≤ ‖Z 0‖ * Real.exp C :=
          mul_le_mul (negPart_le_norm _ _) (Real.exp_le_exp.mpr hj)
            (Real.exp_pos _).le (norm_nonneg _)
        _ ≤ L := le_max_right _ _
  refine ⟨Real.sqrt (‖Z 0‖ ^ 2 * Real.exp (2*L*T)), fun t ht => ?_⟩
  apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact norm_sq_le_of_neg_bound hμ.le hμ1 hZ hL hb ht

private lemma negPart_eventually_lt (z : L2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, negPart z k < ε := by
  have hh := (summable_sq z).tendsto_atTop_zero
  have h' : ∀ᶠ k : ℕ in atTop, z k ^ 2 < ε ^ 2 :=
    hh.eventually (eventually_lt_nhds (show 0 < ε ^ 2 by positivity))
  filter_upwards [h'] with k hk
  unfold negPart
  exact max_lt (by nlinarith) hε

/-- Bounded exposure on a cofinal set of shells, with one uniform bound,
excludes divergence of the critical norm as `t↑T`. -/
theorem norm_bounded_of_cofinal_exposure {μ T C : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) (hC : 0 < C) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hcofinal : ∀ N : ℕ, ∃ K ≥ N, ∀ t ∈ Ico 0 T, negExposure Z K t ≤ C) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M := by
  let D := T * Real.exp C
  have hD : 0 < D := mul_pos hT (Real.exp_pos _)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (negPart_eventually_lt (Z 0) (show 0 < C / D by positivity))
  obtain ⟨K, hKN, hK⟩ := hcofinal N
  apply norm_bounded_of_one_exposure hμ hμ1 hZ hK
  intro k hk
  have h := (lt_div_iff₀ hD).mp (hN k (hKN.trans hk.le))
  dsimp [D] at h
  nlinarith


/-- A solution with a uniformly bounded critical norm on a half-open time
interval extends as a solution to a strictly later time. -/
theorem extend_of_preterminal_norm_bound {μ T M : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hb : ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F μ (W t)) (Icc 0 S) t := by
  have hM : 0 ≤ M := (norm_nonneg (Z 0)).trans (hb 0 ⟨le_rfl,hT⟩)
  let R : ℝ := M + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hTR : 0 ≤ T+1 := by linarith
  obtain ⟨W, hW0, hW⟩ := exists_cut_sol hμ hμ1 hR (Z 0) hTR
  have hagree : EqOn W Z (Ico 0 T) := by
    intro t ht
    have hA : ∀ s ∈ Icc 0 t, HasDerivWithinAt W (G μ R (W s)) (Icc 0 t) s := by
      intro s hs
      have ht' : t ≤ T+1 := by linarith [ht.2]
      exact (hW s (Icc_subset_Icc_right ht' hs)).mono (Icc_subset_Icc_right ht')
    have hB : ∀ s ∈ Icc 0 t, HasDerivWithinAt Z (G μ R (Z s)) (Icc 0 t) s := by
      intro s hs
      have hst : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hr : ‖Z s‖ ≤ R := (hb s hst).trans (by dsimp [R]; linarith)
      simpa [G, cut_eq_self hR hr] using hZ.onClosed ht.2 s hs
    let L : ℝ≥0 := ⟨10*R, by positivity⟩
    have hl : LipschitzWith L (G μ R) := LipschitzWith.of_dist_le_mul fun x y => by
      simpa [dist_eq_norm, L] using G_lip hμ hμ1 hR x y
    have hlip : ∀ s ∈ Ico (0 : ℝ) t,
        LipschitzOnWith L ((fun _ : ℝ => G μ R) s) ((fun _ : ℝ => (univ : Set L2)) s) :=
      fun _ _ => hl.lipschitzOnWith
    have hEq := ODE_solution_unique_of_mem_Icc_right hlip
      (fun s hs => (hA s hs).continuousWithinAt)
      (fun s hs => (hA s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _)
      (fun s hs => (hB s hs).continuousWithinAt)
      (fun s hs => (hB s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _) hW0
    exact hEq (right_mem_Icc.mpr ht.1)
  let δ : ℝ := min (T/2) (min 1 (1/(8*R^2)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδT : δ ≤ T/2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : δ ≤ 1/(8*R^2) := (min_le_right _ _).trans (min_le_right _ _)
  have hδmul : 8 * R^2 * δ ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 8*R^2 by positivity)).mp hδR
    nlinarith only [h]
  refine ⟨T+δ, by linarith, W, hagree, fun t ht => ?_⟩
  have hsub : Icc (0 : ℝ) (T+δ) ⊆ Icc 0 (T+1) :=
    Icc_subset_Icc_right (add_le_add_left hδ1 T)
  have htR : ‖W t‖ ≤ R := by
    by_cases hlt : t < T
    · rw [hagree ⟨ht.1,hlt⟩]
      exact (hb t ⟨ht.1,hlt⟩).trans (by dsimp [R]; linarith)
    let s := T-δ
    have hs : s ∈ Ico 0 T := by dsimp [s]; exact ⟨by linarith, by linarith⟩
    have hs' : s ∈ Icc 0 (T+1) := ⟨hs.1, by linarith [hs.2]⟩
    have hdist := (convex_Icc (0 : ℝ) (T+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hW (fun u _ => norm_G_le hμ hμ1 hR (W u)) hs' (hsub ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [s]; linarith [not_lt.mp hlt])] at hdist
    have hshort : t-s ≤ 2*δ := by dsimp [s]; linarith [ht.2]
    have hmove : ‖W t-W s‖ ≤ 1 := by
      refine hdist.trans ((mul_le_mul_of_nonneg_left hshort (by positivity)).trans ?_)
      nlinarith only [hδmul]
    have hsM : ‖W s‖ ≤ M := by rw [hagree hs]; exact hb s hs
    dsimp [R]
    calc
      ‖W t‖ = ‖(W t-W s)+W s‖ := by rw [sub_add_cancel]
      _ ≤ ‖W t-W s‖+‖W s‖ := norm_add_le _ _
      _ ≤ M+1 := by linarith
  simpa [G, cut_eq_self hR htR] using (hW t (hsub ht)).mono hsub

/-- Continuation past a finite horizon if the exposure is uniformly bounded
on a cofinal set of shells. -/
theorem extend_of_cofinal_exposure {μ T C : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) (hC : 0 < C) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hcofinal : ∀ N : ℕ, ∃ K ≥ N, ∀ t ∈ Ico 0 T, negExposure Z K t ≤ C) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F μ (W t)) (Icc 0 S) t := by
  obtain ⟨M, hM⟩ := norm_bounded_of_cofinal_exposure hμ hμ1 hT hC hZ hcofinal
  exact extend_of_preterminal_norm_bound hμ.le hμ1 hT hZ hM

/-- If the norm is unbounded before `T`, all sufficiently high next-shell
initial negative parts are positive, and at each such shell the preceding
exposure exceeds its logarithmic threshold at a proper time below `T`. -/
theorem exposure_log_lower_of_unbounded {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ N : ℕ, ∀ k ≥ N,
      0 < negPart (Z 0) (k+1) ∧
      ∃ t ∈ Ico 0 T, Real.log (1 / (T * negPart (Z 0) (k+1))) < negExposure Z k t := by
  let D := T * Real.exp 1
  have hD : 0 < D := mul_pos hT (Real.exp_pos _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (negPart_eventually_lt (Z 0) (show 0 < 1/D by positivity))
  have hsmall : ∀ j ≥ N, T * negPart (Z 0) j * Real.exp 1 ≤ 1 := by
    intro j hj
    have h := (lt_div_iff₀ hD).mp (hN j hj)
    dsimp [D] at h
    nlinarith
  refine ⟨N, fun k hk => ?_⟩
  have himpossible : ¬ (∀ t ∈ Ico 0 T, negExposure Z (k+1) t ≤ 1) := by
    intro ha
    exact hunbd (norm_bounded_of_one_exposure hμ hμ1 hZ ha
      (fun j hj => hsmall j (by omega)))
  have hpos : 0 < negPart (Z 0) (k+1) := by
    by_contra! hn
    have hz := hn.antisymm (negPart_nonneg _ _)
    apply himpossible
    intro t ht
    have h := negExposure_recurrence hμ.le ht.1 ht.2.le (hZ.onClosed ht.2) k
    rw [hz, mul_zero, zero_mul] at h
    exact h.trans zero_le_one
  refine ⟨hpos, ?_⟩
  by_contra! hb
  apply himpossible
  intro t ht
  have h := negExposure_recurrence hμ.le ht.1 ht.2.le (hZ.onClosed ht.2) k
  refine h.trans ?_
  calc
    _ ≤ T * negPart (Z 0) (k+1) * Real.exp (Real.log (1/(T * negPart (Z 0) (k+1)))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb t ht)) (by positivity)
    _ = 1 := by rw [Real.exp_log (by positivity)]; field_simp


end Obukhov

