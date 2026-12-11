import Obukhov.TerminalRelativeContinuation
import Obukhov.UniformSupLocal

/-!
# All-sign continuation from a bounded terminal trace with no physical defect

Finite critical truncations of a bounded trace have backward lifespans
independent of their critical norms. Compare each truncation to the
preterminal trajectory in relative physical energy and let the truncation
error tend to zero. This provides a uniform coordinate bound, not a uniform
critical bound on the truncations themselves.
-/

open Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace Obukhov

private lemma bounded_terminal_gronwall {s T C L : ℝ} {W D : ℝ → ℝ}
    (hd : ∀ t ∈ Ico s T, HasDerivWithinAt W (D t) (Ico s T) t)
    (hle : ∀ t ∈ Ico s T, -C * W t ≤ D t)
    (hlim : Tendsto W (𝓝[<] T) (𝓝 L)) {t : ℝ} (ht : t ∈ Ico s T) :
    Real.exp (C*t) * W t ≤ Real.exp (C*T) * L := by
  have hstep (b : ℝ) (htb : t ≤ b) (hb : b < T) :
      Real.exp (C*t) * W t ≤ Real.exp (C*b) * W b := by
    have hsub : Icc t b ⊆ Ico s T := fun u hu => ⟨ht.1.trans hu.1, hu.2.trans_lt hb⟩
    have hc0 : ContinuousOn W (Ico s T) := fun u hu => (hd u hu).continuousWithinAt
    have hc := hc0.mono hsub
    have h := le_mul_exp_integral_Icc (y := fun u => -W u) (y' := fun u => -D u)
      (b := fun _ => -C) (a := t) (T := b) continuous_const hc.neg
      (fun u hu => by
        have hu' := ((hd u (hsub (Ico_subset_Icc_self hu))).mono hsub).neg
        exact hu'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (fun u hu => by nlinarith only [hle u (hsub (Ico_subset_Icc_self hu))])
      b (right_mem_Icc.2 htb)
    have h₁ : W t * Real.exp ((b-t)*(-C)) ≤ W b := by
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (C*b)).le
    calc
      _ = (W t * Real.exp ((b-t)*(-C))) * Real.exp (C*b) := by
        rw [mul_assoc, ← Real.exp_add, show (b-t)*(-C)+C*b=C*t by ring, mul_comm]
      _ ≤ _ := by simpa only [mul_comm (W b) (Real.exp (C*b))] using h₂
  have hev : ∀ᶠ b in 𝓝[<] T, Real.exp (C*t) * W t ≤ Real.exp (C*b) * W b := by
    have h₁ : ∀ᶠ b in 𝓝[<] T, t < b :=
      (eventually_gt_nhds ht.2).filter_mono nhdsWithin_le_nhds
    have h₂ : ∀ᶠ b in 𝓝[<] T, b < T := self_mem_nhdsWithin
    filter_upwards [h₁, h₂] with b htb hb
    exact hstep b htb.le hb
  have hE : Tendsto (fun b : ℝ => Real.exp (C*b)) (𝓝[<] T) (𝓝 (Real.exp (C*T))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt
  exact ge_of_tendsto (hE.mul hlim) hev

private def criticalFiniteSlice (v : ℕ → ℝ) (N : ℕ) : L2 :=
  ∑ k ∈ Finset.range N, lp.single 2 k (v k)

private lemma criticalFiniteSlice_apply (v : ℕ → ℝ) (N k : ℕ) :
    criticalFiniteSlice v N k = if k < N then v k else 0 := by
  simp only [criticalFiniteSlice, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  simp

private lemma weightedFiniteSlice_tendsto {μ : ℝ} (hμ1 : μ ≤ 1) (v : ℕ → ℝ) (P : L2)
    (hP : ∀ k, P k = (Real.sqrt μ)^k * v k) :
    Tendsto (fun N : ℕ => terminalPhysicalScale μ hμ1 (criticalFiniteSlice v N))
      atTop (𝓝 P) := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h := (lp.hasSum_single (p := (2:ℝ≥0∞)) (by norm_num) P).tendsto_sum_nat
  apply h.congr'
  filter_upwards with N
  ext k
  simp only [terminalPhysicalScale_apply, criticalFiniteSlice_apply, lp.coeFn_sum,
    Finset.sum_apply, lp.single_apply]
  by_cases hk : k < N <;> simp [hk, hP]

private lemma relative_terminal_comparison {μ T s M : ℝ} (hμ : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hM : 0 ≤ M) (hsT : s < T) (hs0 : 0 ≤ s)
    {X Y : ℝ → L2} (hX : IsPreterminalSolution μ T X)
    (hY : ∀ t ∈ Icc s T, HasDerivWithinAt Y (F μ (Y t)) (Icc s T) t)
    (hYB : ∀ t ∈ Icc s T, ∀ k, |Y t k| ≤ M)
    {P : L2} (hStrong : Tendsto (fun t => terminalPhysicalScale μ hμ1 (X t)) (𝓝[<] T) (𝓝 P))
    {t : ℝ} (ht : t ∈ Ico s T) :
    Real.exp ((6*M)*t) * physicalSq μ hμ hμ1 (X t-Y t) ≤
      Real.exp ((6*M)*T) * ‖P-terminalPhysicalScale μ hμ1 (Y T)‖^2 := by
  let J := terminalPhysicalScale μ hμ1
  let W := fun t => physicalSq μ hμ hμ1 (X t-Y t)
  have hYc : ContinuousOn Y (Icc s T) := fun u hu => (hY u hu).continuousWithinAt
  have hYleft : Tendsto Y (𝓝[<] T) (𝓝 (Y T)) := by
    have h := (hYc T ⟨hsT.le, le_rfl⟩).mono (Ico_subset_Icc_self : Ico s T ⊆ Icc s T)
    rwa [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsLT hsT] at h
  have hYlim : Tendsto (fun t => J (Y t)) (𝓝[<] T) (𝓝 (J (Y T))) :=
    J.continuous.continuousAt.tendsto.comp hYleft
  have hWlim : Tendsto W (𝓝[<] T) (𝓝 (‖P-J (Y T)‖^2)) := by
    have h := (hStrong.sub hYlim).norm.pow 2
    have heq (u : ℝ) : ‖J (X u-Y u)‖^2 = W u :=
      (terminalPhysicalScale_sq hμ hμ1 _).trans (physicalSq_eq_tsum hμ hμ1 _).symm
    change Tendsto (fun u => ‖J (X u)-J (Y u)‖^2) (𝓝[<] T) (𝓝 (‖P-J (Y T)‖^2)) at h
    simpa only [← map_sub, heq] using h
  have hData (u : ℝ) : ∃ D : ℝ, u ∈ Ico s T →
      HasDerivWithinAt W D (Ico s T) u ∧ -(6*M)*W u ≤ D := by
    by_cases hu : u ∈ Ico s T
    · have hXu := (hX u ⟨hs0.trans hu.1,hu.2⟩).mono
        (show Ico s T ⊆ Ico 0 T from fun _ ht' => ⟨hs0.trans ht'.1,ht'.2⟩)
      have hYu := (hY u ⟨hu.1,hu.2.le⟩).mono (Ico_subset_Icc_self : Ico s T ⊆ Icc s T)
      obtain ⟨D,hD,hDabs⟩ := relative_physical_deriv hμ hμ1 hM hXu hYu
        (hYB u ⟨hu.1,hu.2.le⟩)
      refine ⟨D,fun _ => ⟨hD,?_⟩⟩
      have h₁ := (neg_le_abs D).trans hDabs
      dsimp [W]
      linarith
    · exact ⟨0,fun hu' => (hu hu').elim⟩
  choose D hD using hData
  exact bounded_terminal_gronwall (fun u hu => (hD u hu).1)
    (fun u hu => (hD u hu).2) hWlim ht

/-- A bounded coordinate terminal trace with strong convergence in physical
energy supplies a uniform coordinate bound near the endpoint. -/
theorem coordinates_bounded_of_bounded_strong_terminal_trace
    {μ T M : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hM : 0 < M)
    {X : ℝ → L2} (hX : IsPreterminalSolution μ T X) (v : ℕ → ℝ) (hv : ∀ k, |v k| ≤ M)
    (P : L2) (hP : ∀ k, P k = (Real.sqrt μ)^k * v k)
    (hStrong : Tendsto (fun t => terminalPhysicalScale μ hμ1 (X t)) (𝓝[<] T) (𝓝 P)) :
    ∃ s ∈ Ico 0 T, ∀ t ∈ Ico s T, ∀ k, |X t k| ≤ 2*M := by
  let d := 1/(16*M)
  have hd : 0 < d := by dsimp [d]; positivity
  let s := max 0 (T-d)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hsT : s < T := max_lt hT (by linarith)
  have hsub : Icc s T ⊆ Icc (T-d) T := Icc_subset_Icc_left (le_max_right _ _)
  let J := terminalPhysicalScale μ hμ1
  let E := 6*(2*M)
  refine ⟨s,⟨hs0,hsT⟩,fun t ht k => ?_⟩
  by_contra! hbad
  let δ := |X t k|-2*M
  have hδ : 0 < δ := sub_pos.mpr hbad
  let ρ := (Real.sqrt μ)^k * δ
  have hρ : 0 < ρ := mul_pos (pow_pos (Real.sqrt_pos.mpr hμ) _) hδ
  let ε := Real.sqrt (Real.exp (E*t) * ρ^2 / Real.exp (E*T))
  have hε2 : ε^2 = Real.exp (E*t) * ρ^2 / Real.exp (E*T) := Real.sq_sqrt (by positivity)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have happrox := weightedFiniteSlice_tendsto hμ1 v P hP
  have hEvent := (happrox.sub (tendsto_const_nhds (x := P))).norm.eventually
    (eventually_lt_nhds (show ‖P-P‖ < ε by simpa using hε))
  obtain ⟨N,hN⟩ := hEvent.exists
  have hz : ∀ n, |criticalFiniteSlice v N n| ≤ M := by
    intro n
    rw [criticalFiniteSlice_apply]
    split
    · exact hv n
    · simpa using hM.le
  obtain ⟨Y,hYT,hY,hYb⟩ := uniform_sup_terminal_solution hμ.le hμ1 hM T
    (criticalFiniteSlice v N) hz
  have hcap : |Y t k| ≤ 2*M := hYb t (hsub ⟨ht.1,ht.2.le⟩) k
  have hcmp := relative_terminal_comparison hμ.le hμ1 (show 0 ≤ 2*M by positivity) hsT hs0 hX
    (fun u hu => (hY u (hsub hu)).mono hsub)
    (fun u hu => hYb u (hsub hu)) hStrong ht
  change Real.exp (E*t) * physicalSq μ hμ.le hμ1 (X t-Y t) ≤
    Real.exp (E*T) * ‖P-J (Y T)‖^2 at hcmp
  have hρdiff : ρ ≤ |J (X t-Y t) k| := by
    have h := abs_add_le (X t k-Y t k) (Y t k)
    rw [sub_add_cancel] at h
    have hs : δ ≤ |X t k-Y t k| := by dsimp [δ]; linarith
    simpa only [J,terminalPhysicalScale_apply,lp.coeFn_sub,Pi.sub_apply,abs_mul,
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg μ) k)] using
      mul_le_mul_of_nonneg_left hs (pow_nonneg (Real.sqrt_nonneg μ) k)
  have hsq : ρ^2 ≤ physicalSq μ hμ.le hμ1 (X t-Y t) := by
    rw [physicalSq_eq_tsum, ← terminalPhysicalScale_sq hμ.le hμ1]
    have h := pow_le_pow_left₀ hρ.le hρdiff 2
    rw [sq_abs] at h
    exact h.trans (sq_apply_le _ _)
  have hN' : ‖P-J (Y T)‖ < ε := by
    rw [hYT, norm_sub_rev]
    exact hN
  have hmul := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hN' (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)) (Real.exp_pos (E*T))
  rw [hε2, mul_div_cancel₀ _ (Real.exp_pos (E*T)).ne'] at hmul
  exact (not_le_of_gt hmul) ((mul_le_mul_of_nonneg_left hsq (Real.exp_pos (E*t)).le).trans hcmp)

/-- All-sign continuation from a bounded terminal shell sequence plus strong
physical convergence; unweighted summability of the trace is not assumed. -/
theorem extend_of_bounded_strong_terminal_trace
    {μ T M : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hM : 0 < M)
    {X : ℝ → L2} (hX : IsPreterminalSolution μ T X) (v : ℕ → ℝ) (hv : ∀ k, |v k| ≤ M)
    (P : L2) (hP : ∀ k, P k = (Real.sqrt μ)^k * v k)
    (hStrong : Tendsto (fun t => terminalPhysicalScale μ hμ1 (X t)) (𝓝[<] T) (𝓝 P)) :
    ∃ S > T, ∃ U : ℝ → L2, EqOn U X (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t := by
  obtain ⟨s, hs, hpost⟩ := coordinates_bounded_of_bounded_strong_terminal_trace
    hμ hμ1 hT hM hX v hv P hP hStrong
  have hXearly : ContinuousOn X (Icc 0 s) := fun t ht =>
    ((hX t ⟨ht.1,ht.2.trans_lt hs.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hs.2⟩)).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hXearly
  let L := max B (2*M)
  have hL : 0 ≤ L := (show 0 ≤ 2*M by positivity).trans (le_max_right _ _)
  have hneg (t : ℝ) (ht : t ∈ Ico 0 T) (k : ℕ) : -(X t k) ≤ L := by
    apply (neg_le_abs _).trans
    by_cases h : s ≤ t
    · exact (hpost t ⟨h,ht.2⟩ k).trans (le_max_right _ _)
    · exact ((abs_apply_le _ _).trans (hB t ⟨ht.1,(not_le.mp h).le⟩)).trans (le_max_left _ _)
  refine extend_of_preterminal_norm_bound hμ.le hμ1 hT hX
    (M := Real.sqrt (‖X 0‖^2 * Real.exp (2*L*T))) (fun t ht => ?_)
  apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  have hc : ∀ u ∈ Icc 0 t, HasDerivWithinAt X (F μ (X u)) (Icc 0 t) u :=
    fun u hu => (hX u ⟨hu.1, hu.2.trans_lt ht.2⟩).mono
      (fun _ hv' => ⟨hv'.1,hv'.2.trans_lt ht.2⟩)
  have hcon : ContinuousOn X (Icc 0 t) := fun u hu => (hc u hu).continuousWithinAt
  have hsq := le_mul_exp (y := fun u => ‖X u‖^2)
    (y' := fun u => 2 * ⟪X u, F μ (X u)⟫_ℝ) (T := t) (c := 2*L)
    ((continuous_norm.comp_continuousOn hcon).pow 2)
    (fun u hu => ((hc u (Ico_subset_Icc_self hu)).norm_sq).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (fun u hu => by
      have h := inner_F_le μ hμ.le hμ1 (X u) hL (hneg u ⟨hu.1,hu.2.trans ht.2⟩)
      nlinarith) t (right_mem_Icc.mpr ht.1)
  exact hsq.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by positivity))) (sq_nonneg _))

/-- A bounded coordinate trace carrying all the physical energy continues the
critical trajectory. This strictly weakens the assumption that the trace is
itself a critical vector (the proof then forces that conclusion). -/
theorem extend_of_bounded_terminal_trace_no_defect {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    {X : ℝ → L2} (hX : IsPreterminalSolution μ T X) (v : ℕ → ℝ)
    (hBound : ∃ M : ℝ, ∀ k, |v k| ≤ M)
    (hCoord : ∀ k, Tendsto (fun t => X t k) (𝓝[Ico 0 T] T) (𝓝 (v k)))
    (hEnergy : (∑' k : ℕ, μ^k*(v k)^2) = physicalSq μ hμ.le hμ1 (X 0)) :
    ∃ S > T, ∃ U : ℝ → L2, EqOn U X (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t := by
  obtain ⟨M,hM⟩ := hBound
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨P,hP,_⟩ := terminal_physical_trace_of_coordinates hμ.le hμ1 hT hX hCoord
  have hc (k : ℕ) : Tendsto (fun t => terminalPhysicalScale μ hμ1 (X t) k)
      (𝓝[Ico 0 T] T) (𝓝 (P k)) := by
    rw [hP k]
    simpa only [terminalPhysicalScale_apply] using (hCoord k).const_mul ((Real.sqrt μ)^k)
  have hnorm : ‖P‖ = ‖terminalPhysicalScale μ hμ1 (X 0)‖ := by
    have hq : ‖P‖^2 = ‖terminalPhysicalScale μ hμ1 (X 0)‖^2 := by
      rw [norm_sq_eq_tsum P, terminalPhysicalScale_sq hμ.le hμ1, ←physicalSq_eq_tsum hμ.le hμ1]
      convert hEnergy using 1
      congr 1
      funext k
      rw [hP k, mul_pow, ←pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hμ.le]
    nlinarith [norm_nonneg P, norm_nonneg (terminalPhysicalScale μ hμ1 (X 0))]
  have hLim := (terminal_physical_tendsto_iff_no_defect hμ.le hμ1 hT hX hc).2 hnorm
  rw [nhdsWithin_Ico_eq_nhdsLT hT] at hLim
  exact extend_of_bounded_strong_terminal_trace hμ hμ1 hT hB hX v
    (fun k => (hM k).trans (le_max_left _ _)) P hP hLim

end Obukhov
