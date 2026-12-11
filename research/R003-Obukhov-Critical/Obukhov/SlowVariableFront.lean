import Obukhov.FrozenAheadVariable
import Obukhov.SlowExposureCaps
import Obukhov.OlderExposureAsymptotic

/-! Ordered variable first hits with a cold full unweighted tail. -/

open Filter Set
open scoped Topology
noncomputable section
namespace Obukhov

private lemma slow_hit_closed {μ T s : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hs : s < T) :
    ∀ t ∈ Icc 0 s, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 s) t :=
  fun t ht => (hZ t ⟨ht.1,ht.2.trans_lt hs⟩).mono (fun _ hu => ⟨hu.1,hu.2.trans_lt hs⟩)

theorem variableExposureHits_of_unbounded {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hSeed : Tendsto (fun k : ℕ => Real.exp (H k)*|Z 0 (k+1)|) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ τ : ℕ → ℝ, StrictMono τ ∧
      (∀ n, 1 ≤ H (N+n)) ∧ (∀ n, VariableExposureHit H Z T (N+n) (τ n)) := by
  obtain ⟨N₀,hN₀⟩ := exposure_log_lower_of_unbounded hμ hμ1 hT hZ hunbd
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 ((tendsto_atTop.1 hH) 1)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.1
    (hSeed.eventually (eventually_lt_nhds (show 0 < 1/T by positivity)))
  let N := max N₀ (max N₁ N₂)
  have hL (n : ℕ) : 1 ≤ H (N+n) :=
    hN₁ _ ((le_max_left _ _).trans ((le_max_right N₀ _).trans (Nat.le_add_right _ _)))
  have hSmall (n : ℕ) : T*negPart (Z 0) (N+n+1)*Real.exp (H (N+n)) < 1 := by
    have hN₂n : N₂ ≤ N+n := by dsimp [N]; omega
    have hInit := hN₂ (N+n) hN₂n
    have hInit' := (lt_div_iff₀ hT).mp hInit
    have hpart : negPart (Z 0) (N+n+1) ≤ |Z 0 (N+n+1)| :=
      max_le (neg_le_abs _) (abs_nonneg _)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpart hT.le)
      (Real.exp_pos (H (N+n))).le
    have hm' : T * |Z 0 (N+n+1)| * Real.exp (H (N+n)) < 1 := by
      nlinarith only [hInit']
    exact hm.trans_lt hm'
  have hEach (n : ℕ) : ∃ t, VariableExposureHit H Z T (N+n) t := by
    obtain ⟨ha,S,hS,hLt⟩ := hN₀ (N+n) ((le_max_left _ _).trans (Nat.le_add_right _ _))
    have hHlog : H (N+n) < Real.log (1/(T*negPart (Z 0) (N+n+1))) := by
      apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
      apply (lt_div_iff₀ (mul_pos hT ha)).mpr
      nlinarith only [hSmall n]
    exact exists_olderFirstHit hZ hS (zero_lt_one.trans_le (hL n)) (hHlog.trans hLt)
  choose τ hτ using hEach
  refine ⟨N,τ, strictMono_nat_of_lt_succ ?_,hL,hτ⟩
  intro n
  by_contra! hn
  have ht := (hτ (n+1)).1
  have hA : negExposure Z (N+n) (τ (n+1)) ≤ H (N+n) := by
    rcases hn.lt_or_eq with hlt | heq
    · exact ((hτ n).2.2 _ ⟨ht.1,hlt⟩).le
    · rw [heq,(hτ n).2.1]
  have hrec := negExposure_recurrence hμ.le ht.1 ht.2.le (slow_hit_closed hZ ht.2) (N+n)
  have hcomp := (hrec.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA)
    (mul_nonneg hT.le (show 0 ≤ negPart (Z 0) (N+n+1) from le_max_right _ _)))).trans_lt (hSmall n)
  have he : negExposure Z (N+n+1) (τ (n+1)) = H (N+(n+1)) := by
    simpa [Nat.add_assoc] using (hτ (n+1)).2.1
  rw [he] at hcomp
  exact (not_lt_of_ge (hL (n+1))) hcomp

theorem variableExposureHits_tendsto {μ T : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    {N : ℕ} {τ : ℕ → ℝ} (hfirst : ∀ n, VariableExposureHit H Z T (N+n) (τ n)) :
    Tendsto τ atTop (𝓝 T) := by
  apply tendsto_order.2
  constructor
  · intro S hST
    by_cases hS : 0 ≤ S
    · have hZc : ContinuousOn Z (Icc 0 S) := fun t ht =>
        (slow_hit_closed hZ hST t ht).continuousWithinAt
      obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
      have hM0 : 0 ≤ M := (norm_nonneg (Z 0)).trans (hM 0 ⟨le_rfl,hS⟩)
      have hHs : Tendsto (fun n : ℕ => H (N+n)) atTop atTop := by
        simpa [Nat.add_comm N] using hH.comp (tendsto_add_atTop_nat N)
      filter_upwards [((tendsto_atTop.1 hHs) (M*S+1))] with n hn
      by_contra! hle
      have hτ0 := (hfirst n).1.1
      have hN : ContinuousOn (fun t => negPart (Z t) (N+n)) (Icc 0 S) := by
        unfold negPart
        have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) :=
          continuous_fst.max continuous_snd
        exact hmax.comp_continuousOn
          (((coord (N+n)).continuous.comp_continuousOn hZc).neg.prodMk continuousOn_const)
      have hI : IntervalIntegrable (fun t => negPart (Z t) (N+n)) MeasureTheory.volume 0 (τ n) :=
        (hN.mono (Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc hτ0
      have hC : IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume 0 (τ n) :=
        continuous_const.intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on hτ0 hI hC (fun s hs =>
        (show negPart (Z s) (N+n) ≤ ‖Z s‖ from
          max_le ((neg_le_abs _).trans (abs_apply_le (Z s) _)) (norm_nonneg _)).trans
          (hM s (Icc_subset_Icc_right hle hs)))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      change negExposure Z (N+n) (τ n) ≤ (τ n)*M at hmono
      rw [(hfirst n).2.1] at hmono
      have hm := mul_le_mul_of_nonneg_right hle hM0
      nlinarith only [hm,hmono,hn]
    · exact Filter.Eventually.of_forall fun n => (lt_of_not_ge hS).trans_le (hfirst n).1.1
  · intro S hTS
    exact Filter.Eventually.of_forall fun n => (hfirst n).1.2.trans hTS

/-- A putative finite-time unbounded solution admits ordered arbitrarily high
exposure levels and corresponding windows, with a cold unweighted tail ahead. -/
theorem exists_slow_cold_front_of_unbounded {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ H : ℕ → ℝ, ∃ N : ℕ, ∃ τ : ℕ → ℝ,
      Monotone H ∧ Tendsto H atTop atTop ∧
      Summable (fun i : ℕ => (Real.exp (H (i-1))*Z 0 i)^2) ∧
      Tendsto (fun k : ℕ => Real.exp (H k)*|Z 0 (k+1)|) atTop (𝓝 0) ∧
      StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧
      (∀ n, 1 ≤ H (N+n)) ∧ (∀ n, VariableExposureHit H Z T (N+n) (τ n)) ∧
      (∀ n, ∀ t ∈ Icc (τ n) (τ (n+1)),
        (∑' i : ℕ, (Z t (N+n+2+i))^2) ≤
        (1-μ)⁻¹*(∑' i : ℕ, (Real.exp (H (N+n+2+i-1))*Z 0 (N+n+2+i))^2)) := by
  obtain ⟨H,hmono,hlim,hw,hSeed⟩ := exists_slow_exposure_caps (Z 0)
  obtain ⟨N,τ,hτmono,hL,hτ⟩ := variableExposureHits_of_unbounded hμ hμ1.le hT hZ hunbd H hlim hSeed
  exact ⟨H,N,τ,hmono,hlim,hw,hSeed,hτmono,variableExposureHits_tendsto hZ H hlim hτ,hL,hτ,
    fun n t ht => variableExposureHits_frozen_tail hμ.le hμ1 hZ H hmono hw hτ hτmono n ht⟩

end Obukhov
