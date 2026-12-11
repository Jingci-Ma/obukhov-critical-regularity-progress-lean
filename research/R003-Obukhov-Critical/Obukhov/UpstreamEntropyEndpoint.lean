import Obukhov.UpstreamEntropyLimit
import Obukhov.UpstreamEntropyProper

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

private theorem entropy_integral_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ t in (0:ℝ)..s, f t) :=
  intervalIntegral.continuous_primitive hf.intervalIntegrable 0

private theorem entropy_integral_congr {S : ℝ} (hS : 0 ≤ S) {f g : ℝ → ℝ}
    (he : ∀ t ∈ Icc 0 S, f t = g t) :
    (∫ t in (0:ℝ)..S, f t) = ∫ t in (0:ℝ)..S, g t :=
  intervalIntegral.integral_congr (by simpa only [uIcc_of_le hS] using he)

private theorem entropy_boundary_cont {q w : ℝ} {U : ℝ → ℕ → ℝ}
    (hU : ∀ j, Continuous (fun t => U t j)) (n : ℕ) :
    Continuous (fun t => upstreamYoungBoundary q w n (U t)) := by
  unfold upstreamYoungBoundary
  fun_prop

private theorem entropyAccum_cont {q r w ε : ℝ} (hw : 0 < w) (hε : 0 < ε)
    {U : ℝ → ℕ → ℝ} (hU : ∀ j, Continuous (fun t => U t j)) (n : ℕ) :
    Continuous (upstreamEntropyAccum q r w ε n U) := by
  unfold upstreamEntropyAccum
  apply entropy_integral_continuous
  refine continuous_finset_sum _ (fun k _ => continuous_const.mul ?_)
  exact continuousOn_univ.mp (upstreamEntropyDensity_continuousOn hw hε
    (fun i => (hU i).continuousOn) k)

/-- Terminal-time weighted entropy and vanishing of the weighted
integrated amplitude at large shell index. The endpoint values are
those of any continuous coordinate extension of the proper solution.
This is not a bound on the unweighted critical norm. -/
theorem upstream_entropy_terminal {μ T q ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hq : 0 < q) (hqμ : q^3 = μ) (hε : 0 < ε)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {U : ℝ → ℕ → ℝ} (hU : ∀ j, Continuous (fun t => U t j))
    (hEq : ∀ t ∈ Ico 0 T, ∀ j, U t j = Z t j) :
    Tendsto (fun n => upstreamEntropyAccum q (Real.sqrt μ) (Real.sqrt q) ε n U T)
      atTop (𝓝 (upstreamEntropyPotential q ε (U T) - upstreamEntropyPotential q ε (U 0) +
        (∫ t in (0:ℝ)..T, upstreamYoungBoundary q (Real.sqrt q) 0 (U t)) +
          (1-q)⁻¹ * Real.sqrt q * ε * T)) ∧
    Tendsto (fun n : ℕ => q^n*(∫ t in (0:ℝ)..T, |U t n|)) atTop (𝓝 0) := by
  let r := Real.sqrt μ
  let w := Real.sqrt q
  have hw : 0 < w := Real.sqrt_pos.mpr hq
  have hq1 : q < 1 := by
    by_contra! ht
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht 3
    rw [one_pow,hqμ] at hh
    exact (not_le_of_gt hμ1) hh
  let R := fun n => upstreamEntropyAccum q r w ε n U
  let D := fun n s => ∫ t in (0:ℝ)..s, upstreamYoungBoundary q w n (U t)
  let P := fun n s => upstreamYoungPotential q w ε n (U s)
  let F := fun n s => P n s - P n 0 + D 0 s +
    (∑ k ∈ Finset.range n, q^k)*w*ε*s
  let f := fun s => upstreamEntropyPotential q ε (U s) - upstreamEntropyPotential q ε (U 0) +
    D 0 s + (1-q)⁻¹*w*ε*s
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ s in 𝓝[Ico 0 T] T, s ∈ Ico 0 T := eventually_mem_nhdsWithin
  have hD (n : ℕ) : Continuous (D n) := entropy_integral_continuous (entropy_boundary_cont hU n)
  have hR (n : ℕ) : Continuous (R n) := entropyAccum_cont hw hε hU n
  have hF (n : ℕ) : Continuous (F n) := by
    have hP := upstream_young_potential_continuous (q := q) (w := w) hε hU n
    unfold F P
    fun_prop
  have hRcongr (n : ℕ) (s : ℝ) (hs : s ∈ Ico 0 T) :
      R n s = upstreamEntropyAccum q r w ε n (fun t j => Z t j) s := by
    unfold R upstreamEntropyAccum
    apply entropy_integral_congr hs.1
    intro t ht
    rw [show U t = (fun j => Z t j) from funext (hEq t ⟨ht.1,ht.2.trans_lt hs.2⟩)]
  have hDcongr (n : ℕ) (s : ℝ) (hs : s ∈ Ico 0 T) :
      D n s = ∫ t in (0:ℝ)..s, upstreamYoungBoundary q w n (Z t) := by
    unfold D
    apply entropy_integral_congr hs.1
    intro t ht
    rw [show U t = (fun j => Z t j) from funext (hEq t ⟨ht.1,ht.2.trans_lt hs.2⟩)]
  have hEq0 : U 0 = (fun j => Z 0 j) := funext (hEq 0 ⟨le_rfl,hT⟩)
  have hfin (n : ℕ) (s : ℝ) (hs : s ∈ Ico 0 T) : R n s + D n s = F n s := by
    unfold F P
    rw [hRcongr n s hs,hDcongr n s hs,hDcongr 0 s hs,hEq0,
      show U s = (fun j => Z s j) from funext (hEq s hs)]
    have hb := upstreamEntropy_finite_balance_proper hμ hq hqμ hε hZ hs.1 hs.2 n
    change upstreamEntropyAccum q r w ε n (fun t j => Z t j) s = _ at hb
    linarith only [hb]
  have hfinT (n : ℕ) : R n T + D n T = F n T := by
    have ht1 := ((hR n).add (hD n)).continuousAt.continuousWithinAt
      (x := T) (s := Ico 0 T)
    have ht2 := (hF n).continuousAt.continuousWithinAt (x := T) (s := Ico 0 T)
    exact tendsto_nhds_unique ht1 (ht2.congr' (he.mono (fun s hs => (hfin n s hs).symm)))
  have hfS (s : ℝ) (hs : s ∈ Ico 0 T) :
      Tendsto (fun n => R n s) atTop (𝓝 (f s)) := by
    unfold f
    rw [hDcongr 0 s hs,hEq0,show U s = (fun j => Z s j) from funext (hEq s hs)]
    simp_rw [hRcongr _ s hs]
    exact upstreamEntropyAccum_tendsto_proper hμ hq hq1 hqμ hε hZ hs.1 hs.2
  have hfT : Tendsto f (𝓝[Ico 0 T] T) (𝓝 (f T)) := by
    have hV (j : ℕ) : Tendsto (fun t => Z t j) (𝓝[Ico 0 T] T) (𝓝 (U T j)) :=
      ((hU j).continuousAt.continuousWithinAt).congr' (he.mono (fun t ht => hEq t ht j))
    have ht0 := (upstream_log_functional_tendsto hμ hμ1.le hq.le hq1 hε hZ hV).div_const w
    have ht1 : Tendsto (fun t => upstreamEntropyPotential q ε (U t))
        (𝓝[Ico 0 T] T) (𝓝 (upstreamEntropyPotential q ε (U T))) := by
      refine ht0.congr' (he.mono (fun t ht => ?_))
      change _ = upstreamEntropyPotential q ε (U t)
      rw [show U t = (fun j => Z t j) from funext (hEq t ht)]
      rfl
    have him : Tendsto (fun t : ℝ => t) (𝓝[Ico 0 T] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((ht1.sub_const _).add (hD 0).continuousAt.continuousWithinAt).add
      (him.const_mul ((1-q)⁻¹*w*ε))
  have hRlim : Tendsto (fun n => R n T) atTop (𝓝 (f T)) := by
    apply tendsto_terminal_monotone_cutoff hT hfT hfS
    · exact fun n => (hR n).continuousAt.continuousWithinAt
    · exact fun s hs => upstreamEntropyAccum_mono_index hq.le hw hε hs.1
        (fun j => (hU j).continuousOn)
    · intro n a ha b hb hab
      exact upstreamEntropyAccum_mono_time hq.le hw hε ha.1 hab n
        (fun j => (hU j).continuousOn)
  have hFlim : Tendsto (fun n => F n T) atTop (𝓝 (f T)) := by
    have hP1 := upstream_young_potential_cutoff_tendsto (w := w)
      hμ hμ1.le hT hq.le hq1 hε hZ hU hEq (t := T) ⟨hT.le,le_rfl⟩
    have hP0 := upstream_young_potential_cutoff_tendsto (w := w)
      hμ hμ1.le hT hq.le hq1 hε hZ hU hEq (t := 0) ⟨le_rfl,hT.le⟩
    have hg := (hasSum_geometric_of_lt_one hq.le hq1).tendsto_sum_nat
    exact (((hP1.sub hP0).add_const (D 0 T)).add
      (((hg.mul_const w).mul_const ε).mul_const T))
  refine ⟨hRlim, ?_⟩
  apply tendsto_boundary_load_zero (r := w⁻¹) (B := fun n => D n T)
    (R := fun n => R n T) (F := fun n => F n T) (inv_pos.mpr hw) ?_ ?_ hfinT hRlim hFlim
  · exact fun n => mul_nonneg (pow_nonneg hq.le _) (intervalIntegral.integral_nonneg hT.le
      (fun t _ => abs_nonneg _))
  · intro n
    have hA : IntervalIntegrable (fun t => (w⁻¹*q^n)*|U t n|) volume 0 T :=
      (continuous_const.mul (hU n).abs).intervalIntegrable _ _
    have hh := intervalIntegral.integral_mono_on (μ := volume) hT.le hA
      ((entropy_boundary_cont hU n).intervalIntegrable _ _) (fun t _ => by
        unfold upstreamYoungBoundary
        rw [show (w⁻¹*q^n)*|U t n| = q^n*(|U t n|/w) by ring]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (pow_nonneg hq.le _))
    rw [intervalIntegral.integral_const_mul, mul_assoc] at hh
    exact hh

/-- The terminal space-time entropy is summable as actual nonnegative
shell contributions, not merely bounded on selected finite cutoffs. -/
theorem upstream_entropy_density_summable {μ T q ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hq : 0 < q) (hqμ : q^3 = μ) (hε : 0 < ε)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {U : ℝ → ℕ → ℝ} (hU : ∀ j, Continuous (fun t => U t j))
    (hEq : ∀ t ∈ Ico 0 T, ∀ j, U t j = Z t j) :
    Summable (fun k : ℕ => ∫ t in (0:ℝ)..T,
      q^k*upstreamEntropyDensity (Real.sqrt μ) (Real.sqrt q) ε k (U t)) := by
  let f := fun k : ℕ => ∫ t in (0:ℝ)..T,
    q^k*upstreamEntropyDensity (Real.sqrt μ) (Real.sqrt q) ε k (U t)
  have hw := Real.sqrt_pos.mpr hq
  have hnon (k : ℕ) : 0 ≤ f k :=
    intervalIntegral.integral_nonneg hT.le fun _ _ =>
      mul_nonneg (pow_nonneg hq.le _) (upstreamEntropyDensity_nonneg hw hε _ _)
  have hi (k : ℕ) : IntervalIntegrable (fun t =>
      q^k*upstreamEntropyDensity (Real.sqrt μ) (Real.sqrt q) ε k (U t)) volume 0 T :=
    (continuous_const.mul (continuousOn_univ.mp (upstreamEntropyDensity_continuousOn hw hε
      (fun j => (hU j).continuousOn) k))).intervalIntegrable _ _
  have ht := (upstream_entropy_terminal hμ hμ1 hT hq hqμ hε hZ hU hEq).1
  let B := upstreamEntropyPotential q ε (U T) - upstreamEntropyPotential q ε (U 0) +
    (∫ t in (0:ℝ)..T, upstreamYoungBoundary q (Real.sqrt q) 0 (U t)) +
      (1-q)⁻¹*Real.sqrt q*ε*T
  refine ⟨B,(hasSum_iff_tendsto_nat_of_nonneg hnon B).2 ?_⟩
  refine ht.congr (fun n => ?_)
  unfold upstreamEntropyAccum f
  rw [intervalIntegral.integral_finset_sum (fun i _ => hi i)]

set_option maxHeartbeats 900000 in
/-- Opposite-sign neighboring pairs have a finite weighted integrated
orientation cost on the entire interval, including a finite open endpoint. -/
theorem upstream_opposite_sign_spacetime_summable {μ T q ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hq : 0 < q) (hqμ : q^3 = μ) (hε : 0 < ε)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {U : ℝ → ℕ → ℝ} (hU : ∀ j, Continuous (fun t => U t j))
    (hEq : ∀ t ∈ Ico 0 T, ∀ j, U t j = Z t j) :
    Summable (fun k : ℕ => ∫ t in (0:ℝ)..T,
      ({t : ℝ | U t k * U t (k+1) < 0}).indicator (fun t => q^k*|U t k|) t) := by
  let r := Real.sqrt μ
  let w := Real.sqrt q
  have hw : 0 < w := Real.sqrt_pos.mpr hq
  let f : ℕ → ℝ → ℝ := fun k t => ({t : ℝ | U t k * U t (k+1) < 0}).indicator (fun t => q^k*|U t k|) t
  let e : ℕ → ℝ → ℝ := fun k t => w*(q^k*upstreamEntropyDensity r w ε k (U t))
  have hf0 (k : ℕ) (t : ℝ) : 0 ≤ f k t := by
    by_cases ht : t ∈ {t : ℝ | U t k * U t (k+1) < 0}
    · simp only [f, Set.indicator_of_mem ht]
      positivity
    · simp only [f, Set.indicator_of_notMem ht,le_refl]
  have hec (k : ℕ) : Continuous (e k) :=
    continuous_const.mul (continuous_const.mul (continuousOn_univ.mp
      (upstreamEntropyDensity_continuousOn hw hε (fun j => (hU j).continuousOn) k)))
  have hi (k : ℕ) : IntervalIntegrable (f k) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
    exact ((continuous_const.mul (hU k).abs).continuousOn.integrableOn_compact isCompact_Icc).indicator
      (measurableSet_lt ((hU k).mul (hU (k+1))).measurable measurable_const)
  have hle (k : ℕ) (t : ℝ) : f k t ≤ e k t := by
    by_cases ht : t ∈ {t : ℝ | U t k * U t (k+1) < 0}
    · simp only [f, Set.indicator_of_mem ht]
      have h := upstream_orientation_residual_of_mul_nonpos (U t k) (U t (k+1)) ε hε
        (show U t k*U t (k+1) ≤ 0 from ht.le)
      have hdiv := (div_le_div_iff_of_pos_right hw).2 h
      have hsum : |U t k|/w ≤ upstreamEntropyDensity r w ε k (U t) :=
        hdiv.trans (le_add_of_nonneg_left (sq_nonneg _))
      change q^k*|U t k| ≤ w*(q^k*upstreamEntropyDensity r w ε k (U t))
      rw [div_le_iff₀ hw] at hsum
      convert mul_le_mul_of_nonneg_left hsum (pow_nonneg hq.le k) using 1; ring
    · simp only [f, Set.indicator_of_notMem ht]
      exact mul_nonneg hw.le (mul_nonneg (pow_nonneg hq.le _)
        (upstreamEntropyDensity_nonneg hw hε _ _))
  refine Summable.of_nonneg_of_le (fun k => intervalIntegral.integral_nonneg hT.le
    (fun t _ => hf0 k t)) (fun k => intervalIntegral.integral_mono_on hT.le
      (hi k) ((hec k).intervalIntegrable _ _) (fun t _ => hle k t)) ?_
  simp_rw [e, intervalIntegral.integral_const_mul]
  simpa only [intervalIntegral.integral_const_mul] using
    (upstream_entropy_density_summable hμ hμ1 hT hq hqμ hε hZ hU hEq).mul_left w

end Obukhov
