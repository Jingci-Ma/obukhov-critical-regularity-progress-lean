import Obukhov.TerminalReturnBudget

open Set Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace Obukhov

/-- Physical energy in a fixed suffix of a scaled vector. -/
def physicalTraceTail (W : L2) (k : ℕ) : ℝ :=
  ∑' n : ℕ, (W (k+n))^2

theorem physicalTraceTail_eq_physical_remainder (W : L2) (k : ℕ) :
    physicalTraceTail W k = ‖W‖^2 - ∑ i ∈ Finset.range k, (W i)^2 := by
  unfold physicalTraceTail
  rw [norm_sq_eq_tsum]
  have hs := (summable_sq W).sum_add_tsum_nat_add k
  have hshift : (∑' n : ℕ, (W (k+n))^2) = ∑' n : ℕ, (W (n+k))^2 := by
    exact tsum_congr (fun n => by rw [Nat.add_comm])
  rw [hshift]
  linarith only [hs]

theorem physicalTraceTail_antitone (W : L2) : Antitone (physicalTraceTail W) := by
  intro k j hkj
  rw [physicalTraceTail_eq_physical_remainder,physicalTraceTail_eq_physical_remainder]
  exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hkj) (fun i _ _ => sq_nonneg (W i))) _

theorem physicalTraceTail_proper_eq {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (z : L2) (k : ℕ) :
    physicalTraceTail (terminalPhysicalScale μ hμ1 z) k = μ^k*frozenTailEnergy μ k z := by
  rw [physicalTraceTail_eq_physical_remainder,frozenTailEnergy_physical_remainder hμ hμ1]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [terminalPhysicalScale_apply,mul_pow,←pow_mul,Nat.mul_comm i 2,pow_mul,Real.sq_sqrt hμ]

private theorem physicalTraceTail_coord_le (W : L2) (n : ℕ) :
    (W n)^2 ≤ physicalTraceTail W n := by
  have hs : Summable (fun k : ℕ => (W (n+k))^2) := by
    simpa [Nat.add_comm n] using (summable_nat_add_iff n).2 (summable_sq W)
  simpa using hs.le_tsum 0 (fun _ _ => sq_nonneg _)

private theorem physical_tail_backward_cap {μ T u C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : u ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖) (n : ℕ)
    (hC : 0 ≤ C) (hcapRaw : ∀ t ∈ Ico u T, |Z t n| ≤ C)
    (s : ℝ) (hs : s ∈ Ico u T) :
    physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z s)) (n+1) ≤
      physicalTraceTail W (n+1)*Real.exp
        (2*((T-u)*C)) := by
  have hcap (v w : ℝ) (hv : v ∈ Ico u T) (hw : w ∈ Ico v T) :
      (∫ t in v..w, max (Z t n) 0) ≤ (T-u)*(C) := by
    have hc : ContinuousOn Z (Icc v w) := fun t ht =>
      ((hZ t ⟨hu.1.trans (hv.1.trans ht.1),ht.2.trans_lt hw.2⟩).mono
        (fun s hs => ⟨hu.1.trans (hv.1.trans hs.1),hs.2.trans_lt hw.2⟩)).continuousWithinAt
    have hcz : ContinuousOn (fun t => Z t n) (Icc v w) :=
      (coord n).continuous.comp_continuousOn hc
    have hcc : ContinuousOn (fun t => max (Z t n) 0) (Icc v w) :=
      (continuous_fst.max continuous_snd).comp_continuousOn (hcz.prodMk continuousOn_const)
    have hi := intervalIntegral.integral_mono_on (μ := volume) hw.1
      (hcc.intervalIntegrable_of_Icc hw.1) (intervalIntegrable_const (c := C))
      (fun t ht => max_le ((le_abs_self _).trans
        (hcapRaw t ⟨hv.1.trans ht.1,ht.2.trans_lt hw.2⟩)) hC)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [hv.1,hw.2]) hC)
  have h := frozenTailEnergy_le_terminal_positive_return hμ hμ1 hu hZ hW hN n
    hcap s hs
  have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hμ.le (n+1))
  rw [←physicalTraceTail_proper_eq hμ.le hμ1.le,←mul_assoc,
    terminalNormalizedSuffix_eq_tsum,mul_div_cancel₀ _ (pow_ne_zero _ hμ.ne')] at hmul
  exact hmul

/-- At any ancestor cut, physical conservation caps the local rate of
backward transport. Consequently a hot remote shell implies a lower
bound on the exact terminal physical tail at all older cuts. -/
theorem proper_physical_tail_le_terminal_thermal {μ T u : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : u ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖) (n : ℕ) :
    physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z u)) (n+1) ≤
      physicalTraceTail W (n+1)*Real.exp
        (2*((T-u)*(‖terminalPhysicalScale μ hμ1.le (Z 0)‖/(Real.sqrt μ)^n))) := by
  let r := Real.sqrt μ
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hC : 0 ≤ D/r^n := div_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hcap (t : ℝ) (ht : t ∈ Ico u T) : |Z t n| ≤ D/r^n := by
    have hb := abs_apply_le (terminalPhysicalScale μ hμ1.le (Z t)) n
    rw [terminalPhysicalScale_apply,abs_mul,abs_of_pos (pow_pos hr _),
      terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨hu.1.trans ht.1,ht.2⟩] at hb
    exact (le_div_iff₀ (pow_pos hr _)).2 (by rwa [mul_comm])
  exact physical_tail_backward_cap hμ hμ1 hZ hu hW hN n hC hcap u ⟨le_rfl,hu.2⟩

/-- At an effective unit hit, any cut with intrinsic time at least
the time remaining must keep a definite fraction of the hot site's
physical mass in its terminal tail. No sign is required at that cut. -/
theorem effective_unit_hit_thermal_tail {μ T u : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : u ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    {j n : ℕ} (hn : n < j) (hage : T-u ≤ (Real.sqrt μ)^n)
    (hhit : 1 ≤ effectiveUnitLevel μ T Z j u) :
    ((Real.sqrt μ)^j/(T-u))^2 ≤
      physicalTraceTail W (n+1)*Real.exp (2*‖terminalPhysicalScale μ hμ1.le (Z 0)‖) := by
  let r := Real.sqrt μ
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let P := terminalPhysicalScale μ hμ1.le (Z u)
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hA : 0 < T-u := sub_pos.mpr hu.2
  have hhot := hhit.trans (effectiveUnitLevel_le_raw hμ.le hμ1.le hu.2.le Z j)
  have hx : r^j/(T-u) ≤ |P j| := by
    apply (div_le_iff₀ hA).2
    have hh := mul_le_mul_of_nonneg_left hhot (pow_nonneg hr.le j)
    rw [mul_one] at hh
    dsimp [P,r]
    rw [abs_mul,abs_of_pos (pow_pos hr _)]
    nlinarith only [hh]
  have hsq := pow_le_pow_left₀ (div_nonneg (pow_nonneg hr.le _) hA.le) hx 2
  rw [sq_abs] at hsq
  have hj := physicalTraceTail_coord_le P j
  have hm := (hsq.trans hj).trans (physicalTraceTail_antitone P (by omega : n+1 ≤ j))
  have he := proper_physical_tail_le_terminal_thermal hμ hμ1 hZ hu hW hN n
  have ha : (T-u)*(D/r^n) ≤ D := by
    calc
      _ ≤ r^n*(D/r^n) := mul_le_mul_of_nonneg_right hage
        (div_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
      _ = D := by rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  have hterm : 0 ≤ physicalTraceTail W (n+1) := tsum_nonneg (fun _ => sq_nonneg _)
  exact (hm.trans he).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [ha])) hterm)

/-- A local physical-amplitude cap controls both forward and backward
mass change at the same terminal cut, including the case of zero mass. -/
theorem terminal_thermal_tail_two_sided {μ T u C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : u ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖) (n : ℕ)
    (hC : 0 ≤ C) (hage : T-u ≤ (Real.sqrt μ)^n)
    (hcap : ∀ t ∈ Ico u T, |terminalPhysicalScale μ hμ1.le (Z t) n| ≤ C) :
    physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z u)) (n+1) ≤
      physicalTraceTail W (n+1)*Real.exp (2*C) ∧
    physicalTraceTail W (n+1) ≤
      physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z u)) (n+1)*Real.exp (2*C) := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hp : 0 < r^n := pow_pos hr _
  have htcap (t : ℝ) (ht : t ∈ Ico u T) : |Z t n| ≤ C/r^n := by
    have hh := hcap t ht
    rw [terminalPhysicalScale_apply,abs_mul,abs_of_pos hp] at hh
    exact (le_div_iff₀ hp).2 (by rwa [mul_comm])
  have hc (v w : ℝ) (hv : v ∈ Ico u T) (hw : w ∈ Ico v T) :
      ContinuousOn (fun t => Z t n) (Icc v w) :=
    (coord n).continuous.comp_continuousOn (fun t ht =>
      ((hZ t ⟨hu.1.trans (hv.1.trans ht.1),ht.2.trans_lt hw.2⟩).mono
        (fun s hs => ⟨hu.1.trans (hv.1.trans hs.1),hs.2.trans_lt hw.2⟩)).continuousWithinAt)
  have hBudget (v w : ℝ) (hv : v ∈ Ico u T) (hw : w ∈ Ico v T)
      (f : ℝ → ℝ) (hf : ContinuousOn f (Icc v w))
      (hf_le : ∀ t ∈ Icc v w, f t ≤ |Z t n|) : (∫ t in v..w, f t) ≤ C := by
    have hI := intervalIntegral.integral_mono_on (μ := volume) hw.1
      (hf.intervalIntegrable_of_Icc hw.1) (intervalIntegrable_const (c := C/r^n))
      (fun t ht => (hf_le t ht).trans (htcap t ⟨hv.1.trans ht.1,ht.2.trans_lt hw.2⟩))
    rw [intervalIntegral.integral_const,smul_eq_mul] at hI
    have hh : w-v ≤ r^n := by linarith [hw.2,hv.1,hage]
    exact hI.trans ((mul_le_mul_of_nonneg_right hh (div_nonneg hC hp.le)).trans_eq
      (by rw [mul_comm,div_mul_cancel₀ _ hp.ne']))
  have hposCap (v w : ℝ) (hv : v ∈ Ico u T) (hw : w ∈ Ico v T) :
      (∫ t in v..w, max (Z t n) 0) ≤ C :=
    hBudget v w hv hw _ ((continuous_fst.max continuous_snd).comp_continuousOn ((hc v w hv hw).prodMk continuousOn_const))
      (fun _ _ => max_le (le_abs_self _) (abs_nonneg _))
  have hback := frozenTailEnergy_le_terminal_positive_return hμ hμ1 hu hZ hW hN n
    hposCap u ⟨le_rfl,hu.2⟩
  have hb := mul_le_mul_of_nonneg_left hback (pow_nonneg hμ.le (n+1))
  rw [←physicalTraceTail_proper_eq hμ.le hμ1.le,←mul_assoc,
    terminalNormalizedSuffix_eq_tsum,mul_div_cancel₀ _ (pow_ne_zero _ hμ.ne')] at hb
  refine ⟨hb,?_⟩
  have hT := hu.1.trans_lt hu.2
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hcoord (k : ℕ) : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)) := (coord k).continuous.continuousAt.tendsto.comp hW
  have hlimit := (frozenTailEnergy_tendsto_terminalNormalizedSuffix hμ hμ1.le hZ hcoord hN n).const_mul
    (μ^(n+1))
  rw [terminalNormalizedSuffix_eq_tsum,mul_div_cancel₀ _ (pow_ne_zero _ hμ.ne')] at hlimit
  have hmem : ∀ᶠ v in 𝓝[Ico 0 T] T, v ∈ Ico u T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ←nhdsWithin_Ico_eq_nhdsLT hu.2]
    exact eventually_mem_nhdsWithin
  apply le_of_tendsto hlimit
  filter_upwards [hmem] with v hv
  have h0 : u ∈ Ico u T := ⟨le_rfl,hu.2⟩
  have hneg : (∫ t in u..v, negPart (Z t) n) ≤ C :=
    hBudget u v h0 hv _ ((continuous_fst.max continuous_snd).comp_continuousOn ((hc u v h0 hv).neg.prodMk continuousOn_const))
      (fun _ _ => max_le (neg_le_abs _) (abs_nonneg _))
  have hbound : Real.exp (2*(∫ t in u..v, negPart (Z t) n)) ≤ Real.exp (2*C) :=
    Real.exp_le_exp.mpr (by linarith only [hneg])
  have hfor := (frozenTailEnergy_le_late_exposure hμ.le hμ1.le hZ hu.1 hv.1 hv.2 n).trans
    (mul_le_mul_of_nonneg_left hbound
      (tsum_nonneg (fun _ => by positivity)))
  rw [physicalTraceTail_proper_eq hμ.le hμ1.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left hfor (pow_nonneg hμ.le _)

/-- Strong physical convergence actually gives relative, not merely
absolute, terminal control at any moving cut slower than its own
remaining-time scale. The two inequalities include empty tails. -/
theorem terminal_thermal_tail_relative_tightness {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {W : L2} (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    {u : ℕ → ℝ} {n : ℕ → ℕ}
    (hu : ∀ i, u i ∈ Ico 0 T) (hU : Tendsto u atTop (𝓝 T)) (hn : Tendsto n atTop atTop)
    (hage : ∀ᶠ i : ℕ in atTop, T-u i ≤ (Real.sqrt μ)^(n i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z (u i))) (n i+1) ≤
        (1+ε)*physicalTraceTail W (n i+1) ∧
      physicalTraceTail W (n i+1) ≤
        (1+ε)*physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z (u i))) (n i+1) := by
  let C := Real.log (1+ε)/2
  have hC : 0 < C := by exact half_pos (Real.log_pos (by linarith))
  have heq : Real.exp (2*C) = 1+ε := by
    rw [show 2*C = Real.log (1+ε) by dsimp [C]; ring]
    exact Real.exp_log (by linarith)
  have hdist : ∀ᶠ t in 𝓝[Ico 0 T] T, ‖terminalPhysicalScale μ hμ1.le (Z t)-W‖ < C/2 := by
    have hh := tendsto_norm.comp (hW.sub_const W)
    rw [sub_self,norm_zero] at hh
    exact (tendsto_order.1 hh).2 _ (half_pos hC)
  have hnear : ∀ᶠ t in 𝓝[<] T, ‖terminalPhysicalScale μ hμ1.le (Z t)-W‖ < C/2 := by
    rw [←nhdsWithin_Ico_eq_nhdsLT ((hu 0).1.trans_lt (hu 0).2)]
    exact hdist
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  let v := T-δ/2
  have hv : v < T := by dsimp [v]; linarith
  have hmem (t : ℝ) (ht : t ∈ Ico v T) : ‖terminalPhysicalScale μ hμ1.le (Z t)-W‖ < C/2 := by
    have hd : dist t T < δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
      have hh : T-δ/2 ≤ t := ht.1
      linarith only [hh,hδ]
    exact hball hd ht.2
  have hWzero : Tendsto (fun j => |W j|) atTop (𝓝 0) := by
    have hs : Tendsto (Real.sqrt ∘ fun j : ℕ => (W j)^2) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (summable_sq W).tendsto_atTop_zero
    rw [Real.sqrt_zero] at hs
    exact hs.congr (fun j => Real.sqrt_sq_eq_abs (W j))
  have hsmall := (tendsto_order.1 (hWzero.comp hn)).2 (C/2) (half_pos hC)
  have hU' := (tendsto_order.1 hU).1 v hv
  filter_upwards [hage,hsmall,hU'] with i hi hiW hiU
  have hcap (t : ℝ) (ht : t ∈ Ico (u i) T) :
      |terminalPhysicalScale μ hμ1.le (Z t) (n i)| ≤ C := by
    have hh := hmem t ⟨hiU.le.trans ht.1,ht.2⟩
    let P := terminalPhysicalScale μ hμ1.le (Z t)
    have ha := abs_apply_le (P-W) (n i)
    have ht' := abs_add_le ((P-W) (n i)) (W (n i))
    have he : (P-W) (n i)+W (n i) = P (n i) := by simp
    rw [he] at ht'
    change ‖P-W‖ < C/2 at hh
    change |W (n i)| < C/2 at hiW
    change |P (n i)| ≤ C
    linarith only [hh,ha,ht',hiW]
  have ht := terminal_thermal_tail_two_sided hμ hμ1 hZ (hu i) hW hN (n i) hC.le hi hcap
  rw [heq] at ht
  exact ⟨by simpa only [mul_comm] using ht.1,by simpa only [mul_comm] using ht.2⟩

private theorem exp_sq_mul (M x : ℝ) : (M*Real.exp x)^2 = M^2*Real.exp (2*x) := by
  rw [mul_pow,←Real.exp_nat_mul]
  norm_num

/-- Propagate the exponential terminal physical envelope backwards
through every cut up to its improved intrinsic time scale. -/
theorem physical_tail_boosted_backward_envelope {μ T a β C M : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : a ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (hβ1 : β ≤ 1) (hM : 0 < M)
    (hMD : ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ ≤ M)
    (hMC : C*Real.exp 2 ≤ M^2)
    (hTail : ∀ n : ℕ, physicalTraceTail W (n+1) ≤
      C*Real.exp (2*(β*Real.log (Real.sqrt μ)*((n:ℝ)+1)))) :
    ∀ j : ℕ, (T-a)*M ≤ Real.exp ((1-β)*Real.log (Real.sqrt μ)*(j:ℝ)) →
      ∀ t ∈ Ico a T,
        physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z t)) j ≤
          M^2*Real.exp (2*(β*Real.log (Real.sqrt μ)*(j:ℝ))) := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r < 1 := by dsimp [r]; simpa using Real.sqrt_lt_sqrt hμ.le hμ1
  have hlog := (Real.log_neg hr hr1).le
  have hrpow (n : ℕ) : r^n = Real.exp (Real.log r*(n:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log hr]
  intro j
  induction j with
  | zero =>
    intro _ t ht
    rw [physicalTraceTail_eq_physical_remainder,Finset.range_zero,Finset.sum_empty,sub_zero,
      terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨ha.1.trans ht.1,ht.2⟩]
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hMD _
  | succ n ih =>
    intro hage t ht
    have hage' : (T-a)*M ≤ Real.exp ((1-β)*Real.log r*(n:ℝ)) :=
      hage.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (by exact_mod_cast Nat.le_succ n) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ1) hlog)))
    let U := M*Real.exp ((β-1)*Real.log r*(n:ℝ))
    have hU : 0 ≤ U := mul_nonneg hM.le (Real.exp_nonneg _)
    have hrU : r^n*U = M*Real.exp (β*Real.log r*(n:ℝ)) := by
      rw [hrpow]
      dsimp [U]
      rw [show Real.exp (Real.log r*(n:ℝ))*(M*Real.exp ((β-1)*Real.log r*(n:ℝ))) =
          M*(Real.exp (Real.log r*(n:ℝ))*Real.exp ((β-1)*Real.log r*(n:ℝ))) by ring,
        ←Real.exp_add]
      congr 2
      ring
    have hRaw (s : ℝ) (hs : s ∈ Ico a T) : |Z s n| ≤ U := by
      let P := terminalPhysicalScale μ hμ1.le (Z s)
      have hp := (physicalTraceTail_coord_le P n).trans (ih hage' s hs)
      have hscaled : |P n| ≤ M*Real.exp (β*Real.log r*(n:ℝ)) := by
        apply le_of_sq_le_sq' (by positivity)
        rw [sq_abs,exp_sq_mul]
        exact hp
      change |r^n*Z s n| ≤ M*Real.exp (β*Real.log r*(n:ℝ)) at hscaled
      rw [abs_mul,abs_of_pos (pow_pos hr _),←hrU] at hscaled
      exact le_of_mul_le_mul_left hscaled (pow_pos hr _)
    have hClock : (T-a)*U ≤ 1 := by
      dsimp [U]
      rw [←mul_assoc]
      have hh := mul_le_mul_of_nonneg_right hage'
        (Real.exp_nonneg ((β-1)*Real.log r*(n:ℝ)))
      rw [←Real.exp_add,show (1-β)*Real.log r*(n:ℝ)+(β-1)*Real.log r*(n:ℝ) = 0 by ring,
        Real.exp_zero] at hh
      exact hh
    have hb := physical_tail_backward_cap hμ hμ1 hZ ha hW hN n hU hRaw t ht
    have hex : Real.exp (2*((T-a)*U)) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith only [hClock])
    calc
      _ ≤ physicalTraceTail W (n+1)*Real.exp 2 := hb.trans
        (mul_le_mul_of_nonneg_left hex (tsum_nonneg (fun _ => sq_nonneg _)))
      _ ≤ (C*Real.exp (2*(β*Real.log r*((n:ℝ)+1))))*Real.exp 2 :=
        mul_le_mul_of_nonneg_right (hTail n) (Real.exp_nonneg _)
      _ = (C*Real.exp 2)*Real.exp (2*(β*Real.log r*((n:ℝ)+1))) := by ring
      _ ≤ M^2*Real.exp (2*(β*Real.log r*((n+1:ℕ):ℝ))) := by
        push_cast
        exact mul_le_mul_of_nonneg_right hMC (Real.exp_nonneg _)

/-- The bootstrapped clock has slope (1-β) times the geometric slope. -/
theorem effective_unit_hit_boosted_terminal_clock {μ T u β C M : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : u ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (hβ1 : β ≤ 1) (hM : 0 < M)
    (hMD : ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ ≤ M)
    (hMC : C*Real.exp 2 ≤ M^2)
    (hTail : ∀ n : ℕ, physicalTraceTail W (n+1) ≤
      C*Real.exp (2*(β*Real.log (Real.sqrt μ)*((n:ℝ)+1)))) (j : ℕ)
    (hhit : 1 ≤ effectiveUnitLevel μ T Z j u) :
    -Real.log (T-u) ≤ (1-β)*(-Real.log (Real.sqrt μ))*(j:ℝ)+Real.log M := by
  let r := Real.sqrt μ
  let A := T-u
  let P := terminalPhysicalScale μ hμ1.le (Z u)
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hA : 0 < A := sub_pos.mpr hu.2
  by_contra! hbad
  have hlog : Real.log (A*M) < (1-β)*Real.log r*(j:ℝ) := by
    rw [Real.log_mul hA.ne' hM.ne']
    change (1-β)*(-Real.log r)*(j:ℝ)+Real.log M < -Real.log A at hbad
    linarith only [hbad]
  have hh := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (mul_pos hA hM)] at hh
  have hb := physical_tail_boosted_backward_envelope hμ hμ1 hZ hu hW hN hβ1 hM
    hMD hMC hTail j hh.le u ⟨le_rfl,hu.2⟩
  have hsc : (P j)^2 ≤ M^2*Real.exp (2*(β*Real.log r*(j:ℝ))) :=
    (physicalTraceTail_coord_le P j).trans hb
  have hPc : |P j| ≤ M*Real.exp (β*Real.log r*(j:ℝ)) := by
    apply le_of_sq_le_sq' (by positivity)
    rw [sq_abs,exp_sq_mul]
    exact hsc
  have hhot := hhit.trans (effectiveUnitLevel_le_raw hμ.le hμ1.le hu.2.le Z j)
  have hc : r^j ≤ A*|P j| := by
    have hv := mul_le_mul_of_nonneg_left hhot (pow_nonneg hr.le j)
    rw [mul_one] at hv
    change r^j ≤ A*|r^j*Z u j|
    rw [abs_mul,abs_of_pos (pow_pos hr _)]
    nlinarith only [hv]
  have hg := hc.trans (mul_le_mul_of_nonneg_left hPc hA.le)
  have hgt := mul_lt_mul_of_pos_right hh (Real.exp_pos (β*Real.log r*(j:ℝ)))
  rw [←mul_assoc] at hg
  rw [←Real.exp_add,show (1-β)*Real.log r*(j:ℝ)+β*Real.log r*(j:ℝ) =
      Real.log r*(j:ℝ) by ring] at hgt
  have hrpow : Real.exp (Real.log r*(j:ℝ)) = r^j := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log hr]
  rw [hrpow] at hgt
  exact (not_lt_of_ge hg) hgt

/-- A backward bootstrap driven by the actual terminal spectrum,
without imposing an exponential envelope. No cut can have inflated
by more than exp 2 if all its ancestors fit their terminal budgets. -/
theorem physical_tail_terminal_prefix_envelope {μ T a : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : a ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖) :
    ∀ j : ℕ,
      (∀ k < j, (T-a)*(Real.exp 1*Real.sqrt (physicalTraceTail W k)/(Real.sqrt μ)^k) ≤ 1) →
      ∀ t ∈ Ico a T, physicalTraceTail (terminalPhysicalScale μ hμ1.le (Z t)) j ≤
        physicalTraceTail W j*Real.exp 2 := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  intro j
  induction j with
  | zero =>
    intro _ t ht
    simp only [physicalTraceTail_eq_physical_remainder,Finset.range_zero,Finset.sum_empty,sub_zero]
    rw [terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨ha.1.trans ht.1,ht.2⟩,←hN]
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (by norm_num))
  | succ n ih =>
    intro hbudget t ht
    let V := Real.sqrt (physicalTraceTail W n)
    let U := Real.exp 1*V/r^n
    have hU : 0 ≤ U := by dsimp [U,V]; positivity
    have hUsq : (Real.exp 1*V)^2 = physicalTraceTail W n*Real.exp 2 := by
      rw [mul_pow,←Real.exp_nat_mul]
      dsimp [V]
      rw [Real.sq_sqrt (show 0 ≤ physicalTraceTail W n from tsum_nonneg (fun _ => sq_nonneg _))]
      norm_num [mul_comm]
    have hRaw (s : ℝ) (hs : s ∈ Ico a T) : |Z s n| ≤ U := by
      let P := terminalPhysicalScale μ hμ1.le (Z s)
      have h := (physicalTraceTail_coord_le P n).trans
        (ih (fun k hk => hbudget k (hk.trans (Nat.lt_succ_self n))) s hs)
      have hs' : |P n| ≤ Real.exp 1*V := by
        apply le_of_sq_le_sq' (by dsimp [V]; positivity)
        rwa [sq_abs,hUsq]
      change |r^n*Z s n| ≤ Real.exp 1*V at hs'
      rw [abs_mul,abs_of_pos (pow_pos hr _)] at hs'
      exact (le_div_iff₀ (pow_pos hr _)).2 (by rwa [mul_comm])
    have h := physical_tail_backward_cap hμ hμ1 hZ ha hW hN n hU hRaw t ht
    have hClock : (T-a)*U ≤ 1 := hbudget n (Nat.lt_succ_self n)
    have he := Real.exp_le_exp.mpr (show 2*((T-a)*U) ≤ 2 by linarith only [hClock])
    exact h.trans (mul_le_mul_of_nonneg_left he (tsum_nonneg (fun _ => sq_nonneg _)))

/-- Every effective unit hit forces an intrinsic terminal rate at that
shell or an ancestor. Only the actual terminal spectrum appears, not
the conserved norm substituted separately at every shell. -/
theorem effective_unit_hit_requires_terminal_prefix_rate {μ T u : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : u ∈ Ico 0 T) {W : L2}
    (hW : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W))
    (hN : ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (j : ℕ) (hhit : 1 ≤ effectiveUnitLevel μ T Z j u) :
    ∃ k ≤ j, 1 ≤ (T-u)*(Real.exp 1*Real.sqrt (physicalTraceTail W k)/(Real.sqrt μ)^k) := by
  by_contra! hbad
  let r := Real.sqrt μ
  let V := Real.sqrt (physicalTraceTail W j)
  let U := Real.exp 1*V/r^j
  let P := terminalPhysicalScale μ hμ1.le (Z u)
  have hA := sub_nonneg.mpr hu.2.le
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hb := physical_tail_terminal_prefix_envelope hμ hμ1 hZ hu hW hN
    j (fun k hk => (hbad k hk.le).le) u ⟨le_rfl,hu.2⟩
  have hss : (P j)^2 ≤ physicalTraceTail W j*Real.exp 2 :=
    (physicalTraceTail_coord_le P j).trans hb
  have hs' : |P j| ≤ Real.exp 1*V := by
    apply le_of_sq_le_sq' (by dsimp [V]; positivity)
    rw [sq_abs,mul_pow,←Real.exp_nat_mul]
    dsimp [V]
    rw [Real.sq_sqrt (show 0 ≤ physicalTraceTail W j from tsum_nonneg (fun _ => sq_nonneg _))]
    simpa [mul_comm] using hss
  change |r^j*Z u j| ≤ Real.exp 1*V at hs'
  rw [abs_mul,abs_of_pos (pow_pos hr _)] at hs'
  have hcap : |Z u j| ≤ U :=
    (le_div_iff₀ (pow_pos hr _)).2 (by rwa [mul_comm])
  have hh := (hhit.trans (effectiveUnitLevel_le_raw hμ.le hμ1.le hu.2.le Z j)).trans
    (mul_le_mul_of_nonneg_left hcap hA)
  exact (not_lt_of_ge hh) (hbad j le_rfl)

end Obukhov
