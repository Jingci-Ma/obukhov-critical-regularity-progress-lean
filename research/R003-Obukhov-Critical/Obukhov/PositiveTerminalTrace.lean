import Obukhov.TerminalTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The positive component cannot carry physical energy to infinity at a finite terminal time. -/

open Filter Set MeasureTheory
open scoped Topology BigOperators

noncomputable section
namespace Obukhov

private def pp (z : ℕ → ℝ) (k : ℕ) : ℝ := max (z k) 0
private def pn (z : ℕ → ℝ) (k : ℕ) : ℝ := max (-(z k)) 0

private lemma pp_le_abs (x : ℝ) : max x 0 ≤ |x| :=
  max_le (le_abs_self _) (abs_nonneg _)

private lemma deriv_pp_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_right hx.le,mul_zero]
    apply (hasDerivAt_const x (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self,mul_zero]
    apply hasDerivAt_iff_tendsto.2
    simp only [sub_zero, max_self, zero_pow (by omega : (2:ℕ) ≠ 0), smul_zero, Real.norm_eq_abs]
    have hlim : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 |(0:ℝ)|) :=
        continuous_abs.continuousAt
      rwa [abs_zero] at h
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) hlim
    rw [abs_of_nonneg (sq_nonneg (max y 0))]
    by_cases hy : y = 0
    · simp [hy]
    · have hab : 0 < |y| := abs_pos.mpr hy
      have h := pow_le_pow_left₀ (le_max_right y 0) (pp_le_abs y) 2
      calc
        _ ≤ |y|⁻¹ * |y|^2 := mul_le_mul_of_nonneg_left h (by positivity)
        _ = |y| := by field_simp
  · rw [max_eq_left hx.le]
    have h := (hasDerivAt_id x).pow 2
    have h' : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_left hy.le]

private def PE (μ : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ := μ^k * (pp z k)^2
private def PF (μ : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  2*μ^(k+1)*pp z k*(pp z (k+1))^2
private def PG (μ : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  2*μ^k*pn (prev z) k*(pp z k)^2 + 2*μ^(k+1)*pp z k*(pn z (k+1))^2
private def PEprefix (μ : ℝ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, PE μ z k

private lemma PG_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (z : ℕ → ℝ) (k : ℕ) :
    0 ≤ PG μ z k := by unfold PG pp pn; positivity
private lemma PF_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (z : ℕ → ℝ) (k : ℕ) :
    0 ≤ PF μ z k := by unfold PF pp; positivity

private lemma pos_neg_identity (x : ℝ) :
    x = max x 0 - max (-x) 0 ∧ x^2 = (max x 0)^2+(max (-x) 0)^2 ∧
      max x 0 * x = (max x 0)^2 := by
  by_cases h : 0 ≤ x
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), pow_two]
  · have h' : x ≤ 0 := le_of_not_ge h
    simp [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), pow_two]

private lemma posShell_balance (μ : ℝ) (z : L2) (k : ℕ) :
    μ^k*((2*pp z k)*F μ z k) =
      PF μ z k - (if k = 0 then 0 else PF μ z (k-1)) + PG μ z k := by
  have h1 := (pos_neg_identity (z (k+1))).2.1
  have h2 := (pos_neg_identity (prev z k)).1
  have h3 := (pos_neg_identity (z k)).2.2
  change (z (k+1))^2 = (pp z (k+1))^2+(pn z (k+1))^2 at h1
  change prev z k = pp (prev z) k - pn (prev z) k at h2
  change pp z k * z k = (pp z k)^2 at h3
  rw [F_apply, mul_sub, show (2*pp z k)*(prev z k*z k) =
    2 * prev z k * (pp z k)^2 by rw [←h3]; ring, h1]
  cases k with
  | zero => simp [PF,PG,pp,pn]; ring
  | succ k =>
    simp [PF,PG,pp,pn,pow_succ]
    simp only [prev_succ,pp,pn] at h2
    linear_combination -2*μ^k*μ*(max (z (k+1)) 0)^2*h2

private lemma posPrefix_deriv {μ t : ℝ} {Z : ℝ → L2}
    (hd : HasDerivAt Z (F μ (Z t)) t) (n : ℕ) :
    HasDerivAt (fun s => PEprefix μ (Z s) (n+1))
      (PF μ (Z t) n+∑ k ∈ Finset.range (n+1), PG μ (Z t) k) t := by
  induction n with
  | zero =>
    have h := (deriv_pp_sq (Z t 0)).comp t
      ((coord 0).hasFDerivAt.comp_hasDerivAt t hd)
    have hh := h.const_mul (μ^0)
    change HasDerivAt (fun s => PE μ (Z s) 0)
      (μ^0*((2*pp (Z t) 0)*F μ (Z t) 0)) t at hh
    rw [posShell_balance] at hh
    simpa [PEprefix] using hh
  | succ n ih =>
    have h := (deriv_pp_sq (Z t (n+1))).comp t
      ((coord (n+1)).hasFDerivAt.comp_hasDerivAt t hd)
    have hh := h.const_mul (μ^(n+1))
    change HasDerivAt (fun s => PE μ (Z s) (n+1))
      (μ^(n+1)*((2*pp (Z t) (n+1))*F μ (Z t) (n+1))) t at hh
    rw [posShell_balance] at hh
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hh
    convert ih.add hh using 1
    · funext s
      exact Finset.sum_range_succ _ _
    · rw [Finset.sum_range_succ]
      ring


private lemma posContinuous {μ T v : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hv : v < T) : ContinuousOn Z (Icc 0 v) := by
  intro t ht
  apply HasDerivWithinAt.continuousWithinAt (f' := F μ (Z t))
  exact (hZ t ⟨ht.1,ht.2.trans_lt hv⟩).mono
    (fun _ hs => ⟨hs.1,hs.2.trans_lt hv⟩)

private lemma pp_cont {S : Set ℝ} {Z : ℝ → L2} (hc : ContinuousOn Z S) (k : ℕ) :
    ContinuousOn (fun t => pp (Z t) k) S :=
  (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn
    ((coord k).continuous.comp_continuousOn hc)

private lemma pn_cont {S : Set ℝ} {Z : ℝ → L2} (hc : ContinuousOn Z S) (k : ℕ) :
    ContinuousOn (fun t => pn (Z t) k) S :=
  (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn
    ((coord k).continuous.comp_continuousOn hc).neg

private lemma pf_cont {S : Set ℝ} {μ : ℝ} {Z : ℝ → L2}
    (hc : ContinuousOn Z S) (n : ℕ) : ContinuousOn (fun t => PF μ (Z t) n) S :=
  (continuousOn_const.mul (pp_cont hc n)).mul ((pp_cont hc (n+1)).pow 2)

private lemma pg_cont {S : Set ℝ} {μ : ℝ} {Z : ℝ → L2}
    (hc : ContinuousOn Z S) (k : ℕ) : ContinuousOn (fun t => PG μ (Z t) k) S := by
  have hp : ContinuousOn (fun t => pn (prev (Z t)) k) S := by
    cases k with
    | zero => simpa [pn] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) S)
    | succ k => exact pn_cont hc k
  exact ((continuousOn_const.mul hp).mul ((pp_cont hc k).pow 2)).add
    ((continuousOn_const.mul (pp_cont hc k)).mul ((pn_cont hc (k+1)).pow 2))

private theorem posPrefix_sub_eq {μ T u v : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (n : ℕ) :
    PEprefix μ (Z v) (n+1)-PEprefix μ (Z u) (n+1) =
      (∫ s in u..v, PF μ (Z s) n) + ∫ s in u..v, ∑ k ∈ Finset.range (n+1), PG μ (Z s) k := by
  have hc := (posContinuous hZ hv).mono (Icc_subset_Icc hu le_rfl)
  have hh := pf_cont (μ := μ) hc n
  have hg : ContinuousOn (fun s => ∑ k ∈ Finset.range (n+1), PG μ (Z s) k) (Icc u v) :=
    continuousOn_finset_sum _ (fun k _ => pg_cont hc k)
  have hE : ContinuousOn (fun s => PEprefix μ (Z s) (n+1)) (Icc u v) :=
    continuousOn_finset_sum _ (fun k _ => continuousOn_const.mul ((pp_cont hc k).pow 2))
  have hd (s : ℝ) (hs : s ∈ Ioo u v) := posPrefix_deriv
    ((hZ s ⟨hu.trans hs.1.le,hs.2.trans hv⟩).hasDerivAt
      (Ico_mem_nhds (hu.trans_lt hs.1) (hs.2.trans hv))) n
  rw [← intervalIntegral.integral_add (hh.intervalIntegrable_of_Icc huv)
    (hg.intervalIntegrable_of_Icc huv)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hE hd
    ((hh.add hg).intervalIntegrable_of_Icc huv)).symm

private theorem posPrefix_le_later_add_flux {μ T s t : ℝ} {Z : ℝ → L2}
    (hμ : 0 ≤ μ) (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T)
    (hst : s ≤ t) (ht : t < T) (n : ℕ) :
    PEprefix μ (Z s) (n+1) ≤ PEprefix μ (Z t) (n+1) + ∫ a in 0..s, PF μ (Z a) n := by
  let G := fun a => ∑ k ∈ Finset.range (n+1), PG μ (Z a) k
  have hG : ContinuousOn G (Icc 0 t) :=
    continuousOn_finset_sum _ (fun k _ => pg_cont (posContinuous hZ ht) k)
  have hIg : 0 ≤ ∫ a in s..t, G a :=
    intervalIntegral.integral_nonneg hst (fun _ _ => Finset.sum_nonneg (fun _ _ => PG_nonneg hμ _ _))
  have hIntg := hG.intervalIntegrable_of_Icc (μ := volume) (hs.1.trans hst)
  have hgs := hIntg.mono_set (show uIcc 0 s ⊆ uIcc 0 t from by
    rw [uIcc_of_le hs.1,uIcc_of_le (hs.1.trans hst)]; exact Icc_subset_Icc le_rfl hst)
  have hgt := hIntg.mono_set (show uIcc s t ⊆ uIcc 0 t from by
    rw [uIcc_of_le hst,uIcc_of_le (hs.1.trans hst)]; exact Icc_subset_Icc hs.1 le_rfl)
  have hGa := intervalIntegral.integral_add_adjacent_intervals hgs hgt
  have hIf : 0 ≤ ∫ a in 0..t, PF μ (Z a) n :=
    intervalIntegral.integral_nonneg (hs.1.trans hst) (fun _ _ => PF_nonneg hμ _ _)
  have hS := posPrefix_sub_eq hZ le_rfl hs.1 hs.2 n
  have hT := posPrefix_sub_eq hZ le_rfl (hs.1.trans hst) ht n
  change _ = _ + ∫ a in 0..s, G a at hS
  change _ = _ + ∫ a in 0..t, G a at hT
  linarith only [hS,hT,hGa,hIg,hIf]

private theorem posFlux_tendsto_zero {μ T s : ℝ} {Z : ℝ → L2}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T) :
    Tendsto (fun n => ∫ a in 0..s, PF μ (Z a) n) atTop (𝓝 0) := by
  have hc := posContinuous hZ hs.2
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC0 : 0 ≤ C := (norm_nonneg (Z 0)).trans (hC 0 ⟨le_rfl,hs.1⟩)
  have hB : ∀ n : ℕ, (∫ a in 0..s, PF μ (Z a) n) ≤ s*(2*C^3*μ^(n+1)) := by
    intro n
    have hh := intervalIntegral.integral_mono_on (μ := volume) hs.1
      ((pf_cont (μ := μ) hc n).intervalIntegrable_of_Icc hs.1)
      (intervalIntegrable_const (c := 2*C^3*μ^(n+1)) (a := 0) (b := s)) (fun a ha => ?_)
    · simpa [mul_assoc,mul_left_comm,mul_comm] using hh
    · have hb (k : ℕ) : pp (Z a) k ≤ C :=
        (pp_le_abs _).trans ((abs_apply_le _ _).trans (hC a ha))
      unfold PF
      have hmul := mul_le_mul (hb n)
        (pow_le_pow_left₀ (le_max_right _ _) (hb (n+1)) 2) (sq_nonneg _) hC0
      calc
        _ = (2*μ^(n+1))*(pp (Z a) n*(pp (Z a) (n+1))^2) := by ring
        _ ≤ (2*μ^(n+1))*(C*C^2) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by ring
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).const_mul (s*(2*C^3*μ))
  refine squeeze_zero (fun _ => intervalIntegral.integral_nonneg hs.1
    (fun _ _ => PF_nonneg hμ0 _ _)) hB ?_
  simpa [pow_succ, mul_assoc,mul_left_comm,mul_comm] using hpow

/-- If componentwise limiting vectors have no greater approximating norm, convergence is
strong in the Hilbert shell space. -/
theorem l2_tendsto_of_coordinates_of_eventual_norm_le {ι : Type*}
    {l : Filter ι} [l.NeBot] {U : ι → L2} {W : L2}
    (hnorm : ∀ᶠ t in l, ‖U t‖ ≤ ‖W‖)
    (hpoint : ∀ k, Tendsto (fun t => U t k) l (𝓝 (W k))) :
    Tendsto U l (𝓝 W) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  by_contra hevent
  have hfreq : ∃ᶠ t in l, ε ≤ ‖U t-W‖ := by
    change ¬ (∀ᶠ t in l, ¬ ε ≤ ‖U t-W‖)
    simpa only [not_le, ←dist_eq_norm] using hevent
  let l' := l ⊓ 𝓟 {t | ε ≤ ‖U t-W‖}
  haveI : l'.NeBot := frequently_iff_neBot.1 hfreq
  have hd : ∀ᶠ t in l', ε ≤ ‖U t-W‖ := mem_inf_of_right (mem_principal_self _)
  let Q := 4*‖W‖^2-ε^2
  have hsq : ∀ᶠ t in l', ‖U t+W‖^2 ≤ Q := by
    filter_upwards [hnorm.filter_mono (show l' ≤ l from inf_le_left), hd] with t hN hD
    have hp := parallelogram_law_with_norm ℝ (U t) W
    have hn := pow_le_pow_left₀ (norm_nonneg _) hN 2
    have hh := pow_le_pow_left₀ he.le hD 2
    dsimp [Q]
    nlinarith only [hp,hh,hn]
  have hQ : 0 ≤ Q := by
    obtain ⟨t,ht⟩ := hsq.exists
    exact (sq_nonneg _).trans ht
  have hB : ∀ᶠ t in l', ‖U t+W‖ ≤ Real.sqrt Q := by
    filter_upwards [hsq] with t ht
    apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt hQ]
  have hF : Tendsto (fun t => ((U t+W : L2) : ℕ → ℝ)) l'
      (𝓝 (((W+W : L2)) : ℕ → ℝ)) := by
    apply tendsto_pi_nhds.2
    intro k
    exact ((hpoint k).mono_left (show l' ≤ l from inf_le_left)).add_const _
  have hh := lp.norm_le_of_tendsto hB hF
  have hhh := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hWW : ‖W+W‖ = 2*‖W‖ := by
    rw [←two_smul ℝ W, norm_smul]
    norm_num
  rw [hWW,Real.sq_sqrt hQ] at hhh
  dsimp [Q] at hhh
  nlinarith only [hhh,sq_pos_of_pos he]

/-- The nonnegative component of a square-summable shell vector. -/
def terminalPositive (z : L2) : L2 :=
  ⟨fun k => max (z k) 0, (memℓp_two_iff _).mpr <|
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      rw [← sq_abs (z k)]
      exact pow_le_pow_left₀ (le_max_right _ _) (pp_le_abs _) 2) (summable_sq z)⟩

@[simp] theorem terminalPositive_apply (z : L2) (k : ℕ) :
    terminalPositive z k = max (z k) 0 := rfl

private lemma posPrefix_eq {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : L2) (n : ℕ) :
    PEprefix μ z n = ∑ k ∈ Finset.range n,
      (terminalPositive (terminalPhysicalScale μ hμ1 z) k)^2 := by
  unfold PEprefix
  apply Finset.sum_congr rfl
  intro k _
  rw [terminalPositive_apply,terminalPhysicalScale_apply,
    show max ((Real.sqrt μ)^k*z k) 0 = (Real.sqrt μ)^k*max (z k) 0 from by
      rcases le_total 0 (z k) with h|h
      · rw [max_eq_left h,max_eq_left (mul_nonneg (by positivity) h)]
      · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) h),mul_zero]]
  rw [mul_pow, ←pow_mul, Nat.mul_comm k 2,pow_mul,Real.sq_sqrt hμ0]
  rfl

private lemma posPrefix_limit {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : L2) :
    Tendsto (fun n => PEprefix μ z (n+1)) atTop
      (𝓝 (‖terminalPositive (terminalPhysicalScale μ hμ1 z)‖^2)) := by
  simp only [posPrefix_eq hμ0 hμ1, norm_sq_eq_tsum]
  exact ((summable_sq _).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- At every proper time, the physical norm of the positive component is at
most the corresponding norm of the coordinate endpoint trace. -/
theorem terminalPositive_norm_le_trace {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
              (𝓝[Ico 0 T] T) (𝓝 (W k))) {s : ℝ} (hs : s ∈ Ico 0 T) :
    ‖terminalPositive (terminalPhysicalScale μ hμ1.le (Z s))‖ ≤ ‖terminalPositive W‖ := by
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hpos (k : ℕ) : Tendsto (fun t => terminalPositive (terminalPhysicalScale μ hμ1.le (Z t)) k)
      l (𝓝 (terminalPositive W k)) := by
    simp only [terminalPositive_apply]
    exact (hW k).max tendsto_const_nhds
  have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  have hlate : ∀ᶠ t in l, s < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2)
  have hbound (n : ℕ) : PEprefix μ (Z s) (n+1) ≤
      (∑ k ∈ Finset.range (n+1), (terminalPositive W k)^2) + ∫ a in 0..s, PF μ (Z a) n := by
    have hh : Tendsto (fun t => PEprefix μ (Z t) (n+1)) l
        (𝓝 (∑ k ∈ Finset.range (n+1), (terminalPositive W k)^2)) := by
      simp only [posPrefix_eq hμ0 hμ1.le]
      exact tendsto_finset_sum _ (fun k _ => (hpos k).pow 2)
    apply ge_of_tendsto (hh.add_const _)
    filter_upwards [he, hlate] with t ht hst
    exact posPrefix_le_later_add_flux hμ0 hZ hs hst.le ht.2 n
  have hsum := ((summable_sq (terminalPositive W)).hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  have hl := le_of_tendsto_of_tendsto (posPrefix_limit hμ0 hμ1.le (Z s))
    (hsum.add (posFlux_tendsto_zero hμ0 hμ1 hZ hs)) (.of_forall hbound)
  rw [add_zero, ← norm_sq_eq_tsum] at hl
  exact le_of_sq_le_sq' (norm_nonneg _) hl

/-- The positive physical component converges strongly at a finite endpoint.
Any failure of full physical convergence must be in the negative component. -/
theorem terminalPositive_tendsto {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
              (𝓝[Ico 0 T] T) (𝓝 (W k))) :
    Tendsto (fun t => terminalPositive (terminalPhysicalScale μ hμ1.le (Z t)))
      (𝓝[Ico 0 T] T) (𝓝 (terminalPositive W)) := by
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  apply l2_tendsto_of_coordinates_of_eventual_norm_le
    (he.mono (fun _ ht => terminalPositive_norm_le_trace hμ0 hμ1 hT hZ hW ht))
  intro k
  simp only [terminalPositive_apply]
  exact (hW k).max tendsto_const_nhds

/-- The nonnegative local mixed-sign production in the positive energy law. -/
def positivePhysicalGain (μ : ℝ) (z : L2) (k : ℕ) : ℝ := PG μ z k

/-- Backward physical flux between two positive shells, counted positively. -/
def positivePhysicalFlux (μ : ℝ) (z : L2) (k : ℕ) : ℝ := PF μ z k

theorem positivePhysicalGain_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (z : L2) (k : ℕ) :
    0 ≤ positivePhysicalGain μ z k := PG_nonneg hμ z k

theorem positivePhysicalFlux_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (z : L2) (k : ℕ) :
    0 ≤ positivePhysicalFlux μ z k := PF_nonneg hμ z k

theorem positivePhysicalGain_formula (μ : ℝ) (z : L2) (k : ℕ) :
    positivePhysicalGain μ z k =
      2*μ^k*max (-(prev z k)) 0*(max (z k) 0)^2 +
      2*μ^(k+1)*max (z k) 0*(negPart z (k+1))^2 := rfl

theorem positivePhysicalFlux_formula (μ : ℝ) (z : L2) (k : ℕ) :
    positivePhysicalFlux μ z k = 2*μ^(k+1)*max (z k) 0*(max (z (k+1)) 0)^2 := rfl

theorem continuousOn_positivePhysicalGain {S : Set ℝ} {μ : ℝ} {Z : ℝ → L2}
    (h : ContinuousOn Z S) (k : ℕ) :
    ContinuousOn (fun t => positivePhysicalGain μ (Z t) k) S := pg_cont h k

theorem continuousOn_positivePhysicalFlux {S : Set ℝ} {μ : ℝ} {Z : ℝ → L2}
    (h : ContinuousOn Z S) (k : ℕ) :
    ContinuousOn (fun t => positivePhysicalFlux μ (Z t) k) S := pf_cont h k

/-- Exact positive-energy balance on every finite prefix and proper interval. -/
theorem positivePhysical_prefix_balance {μ T u v : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v < T) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (terminalPositive (terminalPhysicalScale μ hμ1 (Z v)) k)^2) -
    (∑ k ∈ Finset.range (n+1), (terminalPositive (terminalPhysicalScale μ hμ1 (Z u)) k)^2) =
      (∫ s in u..v, positivePhysicalFlux μ (Z s) n) +
      ∫ s in u..v, ∑ k ∈ Finset.range (n+1), positivePhysicalGain μ (Z s) k := by
  rw [← posPrefix_eq hμ0 hμ1, ← posPrefix_eq hμ0 hμ1]
  exact posPrefix_sub_eq hZ hu huv hv n

theorem positivePhysicalFlux_proper_tendsto_zero {μ T s : ℝ} {Z : ℝ → L2}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T) :
    Tendsto (fun n => ∫ a in 0..s, positivePhysicalFlux μ (Z a) n) atTop (𝓝 0) :=
  posFlux_tendsto_zero hμ0 hμ1 hZ hs

end Obukhov
