import Obukhov.ExposureWindows
import Obukhov.ExposurePhysical
import Obukhov.WindowSeries

/-!
# Exposure first hits and a necessary logarithmic summability criterion

All time integrals in this module are over proper compact subintervals of
the hypothesized maximal half-open solution interval.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Obukhov

private lemma hits_onClosed {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hST : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1, ht.2.trans_lt hST⟩).mono
    (fun _ hs => ⟨hs.1, hs.2.trans_lt hST⟩)

private lemma hits_exposure_continuous {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS0 : 0 ≤ S) (hST : S < T) (k : ℕ) :
    ContinuousOn (negExposure Z k) (Icc 0 S) := by
  have hZc : ContinuousOn Z (Icc 0 S) := fun t ht => (hits_onClosed hZ hST t ht).continuousWithinAt
  let W := clampPath hS0 Z
  have hW : Continuous W := continuous_clampPath hS0 hZc
  have hN : Continuous (fun s => negPart (W s) k) :=
    (continuous_coord_comp hW k).neg.max continuous_const
  have hP := continuous_primitive' hN (0 : ℝ)
  apply hP.continuousOn.congr
  intro t ht
  unfold negExposure
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  simp [W, clampPath_of_mem hS0 Z (Icc_subset_Icc_right ht.2 hs)]

/-- First proper time at which the cumulative exposure of one shell is one. -/
def FirstExposureHit (Z : ℝ → L2) (T : ℝ) (k : ℕ) (s : ℝ) : Prop :=
  s ∈ Ico 0 T ∧ negExposure Z k s = 1 ∧
    ∀ t ∈ Ico 0 s, negExposure Z k t < 1

/-- If a proper-time exposure exceeds one, its first unit hit exists. -/
theorem exists_firstExposureHit {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S ∈ Ico 0 T)
    {k : ℕ} (hlt : 1 < negExposure Z k S) :
    ∃ t, FirstExposureHit Z T k t := by
  have hc := hits_exposure_continuous hZ hS.1 hS.2 k
  let H : Set ℝ := Icc 0 S ∩ (negExposure Z k) ⁻¹' Ici 1
  have hH : IsCompact H := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hHn : H.Nonempty := ⟨S, right_mem_Icc.mpr hS.1, hlt.le⟩
  obtain ⟨τ, hτ, hmin⟩ := hH.exists_isLeast hHn
  have hτ0 : 0 ≤ τ := hτ.1.1
  have hτS : τ ≤ S := hτ.1.2
  have hA : 1 ≤ negExposure Z k τ := hτ.2
  have hA0 : negExposure Z k 0 = 0 := by simp [negExposure]
  have hτc : ContinuousOn (negExposure Z k) (Icc 0 τ) :=
    hc.mono (Icc_subset_Icc_right hτS)
  have hi : 1 ∈ Icc (negExposure Z k 0) (negExposure Z k τ) := ⟨by rw [hA0]; norm_num, hA⟩
  obtain ⟨u, hu, hAu⟩ := intermediate_value_Icc hτ0 hτc hi
  have huH : u ∈ H := ⟨Icc_subset_Icc_right hτS hu, by exact hAu.ge⟩
  have huτ : u = τ := hu.2.antisymm (hmin huH)
  refine ⟨τ, ⟨hτ0, hτS.trans_lt hS.2⟩, by simpa [huτ] using hAu, fun t ht => ?_⟩
  by_contra! hge
  have htH : t ∈ H := ⟨⟨ht.1, ht.2.le.trans hτS⟩, hge⟩
  exact (not_le_of_gt ht.2) (hmin htH)

private lemma hits_negPart_eventually_lt (z : L2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, negPart z k < ε := by
  have hh := (summable_sq z).tendsto_atTop_zero
  have he : ∀ᶠ k : ℕ in atTop, z k ^ 2 < ε ^ 2 :=
    hh.eventually (eventually_lt_nhds (show 0 < ε ^ 2 by positivity))
  filter_upwards [he] with k hk
  unfold negPart
  exact max_lt (by nlinarith) hε

/-- At a putative finite-time unbounded norm, every sufficiently high shell
has a first proper unit exposure hit. Consecutive hits are strictly ordered. -/
theorem firstExposureHits_of_unbounded {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ N : ℕ, ∃ τ : ℕ → ℝ, ∀ n : ℕ,
      0 < negPart (Z 0) (N+n+1) ∧
      T * negPart (Z 0) (N+n+1) * Real.exp 1 ≤ 1/2 ∧
      FirstExposureHit Z T (N+n) (τ n) ∧ τ n < τ (n+1) := by
  obtain ⟨N₀, hN₀⟩ := exposure_log_lower_of_unbounded hμ hμ1 hT hZ hunbd
  let D := T * Real.exp 1
  have hD : 0 < D := mul_pos hT (Real.exp_pos _)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (hits_negPart_eventually_lt (Z 0) (show 0 < (1/2)/D by positivity))
  let N := max N₀ N₁
  have hdata : ∀ n : ℕ, 0 < negPart (Z 0) (N+n+1) ∧
      T * negPart (Z 0) (N+n+1) * Real.exp 1 ≤ 1/2 ∧
      ∃ t, FirstExposureHit Z T (N+n) t := by
    intro n
    have hkn : N ≤ N+n := Nat.le_add_right _ _
    obtain ⟨hpos, S, hS, hslog⟩ := hN₀ (N+n) ((le_max_left _ _).trans hkn)
    have hsm0 := (lt_div_iff₀ hD).mp (hN₁ (N+n+1) ((le_max_right N₀ N₁).trans (hkn.trans (Nat.le_succ _))))
    have hsm : T * negPart (Z 0) (N+n+1) * Real.exp 1 ≤ 1/2 := by
      dsimp [D] at hsm0
      nlinarith
    have hTa : 0 < T * negPart (Z 0) (N+n+1) := mul_pos hT hpos
    have hone : (1 : ℝ) < Real.log (1 / (T * negPart (Z 0) (N+n+1))) := by
      apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
      apply (lt_div_iff₀ hTa).mpr
      nlinarith
    exact ⟨hpos, hsm, exists_firstExposureHit hZ hS (hone.trans hslog)⟩
  choose τ hτ using fun n => (hdata n).2.2
  refine ⟨N, τ, fun n => ⟨(hdata n).1, (hdata n).2.1, hτ n, ?_⟩⟩
  by_contra! hle
  have ht := (hτ (n+1)).1
  have hA : negExposure Z (N+n) (τ (n+1)) ≤ 1 := by
    rcases hle.lt_or_eq with hlt | heq
    · exact ((hτ n).2.2 _ ⟨ht.1, hlt⟩).le
    · rw [heq, (hτ n).2.1]
  have h := negExposure_recurrence hμ.le ht.1 ht.2.le (hits_onClosed hZ ht.2) (N+n)
  have hhit : negExposure Z (N+n+1) (τ (n+1)) = 1 := by
    simpa [Nat.add_assoc] using (hτ (n+1)).2.1
  rw [hhit] at h
  have h' : T * negPart (Z 0) (N+n+1) * Real.exp (negExposure Z (N+n) (τ (n+1))) ≤
      T * negPart (Z 0) (N+n+1) * Real.exp 1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA)
      (mul_nonneg hT.le (le_max_right _ _))
  linarith [(hdata n).2.1, h.trans h']

private lemma hits_neg_continuous {S : ℝ} {Z : ℝ → L2}
    (hZ : ContinuousOn Z (Icc 0 S)) (k : ℕ) :
    ContinuousOn (fun s => negPart (Z s) k) (Icc 0 S) := by
  unfold negPart
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hneg := ((coord k).continuous.comp_continuousOn hZ).neg
  exact hmax.comp_continuousOn (hneg.prodMk continuousOn_const)

theorem hits_physical_window {μ T τ σ E : ℝ}
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hE : ∀ t ∈ Ico 0 T, ∀ k, (Real.sqrt μ)^k * negPart (Z t) k ≤ E)
    (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) (hσ : σ < T) (k : ℕ) :
    (Real.sqrt μ)^k * (negExposure Z k σ - negExposure Z k τ) ≤ E * (σ-τ) := by
  have hc : ContinuousOn Z (Icc 0 σ) := fun s hs =>
    (hits_onClosed hZ hσ s hs).continuousWithinAt
  have hn := hits_neg_continuous hc k
  have h0τ : IntervalIntegrable (fun s => negPart (Z s) k) MeasureTheory.volume 0 τ :=
    (hn.mono (by rw [uIcc_of_le hτ]; exact Icc_subset_Icc_right hτσ)).intervalIntegrable
  have hτσ' : IntervalIntegrable (fun s => negPart (Z s) k) MeasureTheory.volume τ σ :=
    (hn.mono (by rw [uIcc_of_le hτσ]; exact Icc_subset_Icc hτ le_rfl)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h0τ hτσ'
  have hmono := intervalIntegral.integral_mono_on hτσ
    (hτσ'.const_mul ((Real.sqrt μ)^k))
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) τ σ :
      IntervalIntegrable (fun _ : ℝ => E) MeasureTheory.volume τ σ)
    (fun t ht => hE t ⟨hτ.trans ht.1, ht.2.trans_lt hσ⟩ k)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold negExposure
  rw [← hsplit, add_sub_cancel_left]
  linarith

/-- A first-hit window pays the geometric-weighted logarithmic cost from the
physical shell amplitude bound. The horizon version drops the stronger
window-duration correction; that correction is retained in ExposureWindows. -/
theorem firstHit_weighted_charge {μ T τ σ E : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hE : ∀ t ∈ Ico 0 T, ∀ k, (Real.sqrt μ)^k * negPart (Z t) k ≤ E)
    (hτ : 0 ≤ τ) (hτσ : τ < σ) (hσ : σ < T) (k : ℕ)
    (hfirst : negExposure Z k τ = 1) (hnext : negExposure Z (k+1) σ = 1)
    (hpos : 0 < negPart (Z 0) (k+1))
    (hsmall : T * negPart (Z 0) (k+1) * Real.exp 1 ≤ 1/2) :
    (Real.sqrt μ)^k * (Real.log (1/(T*negPart (Z 0) (k+1))) - (Real.log 2+1)) ≤
      E * (σ-τ) := by
  let a := negPart (Z 0) (k+1)
  have ha : 0 < a := hpos
  have hTa := mul_pos hT ha
  have hda : 0 < (σ-τ)*a := mul_pos (sub_pos.mpr hτσ) ha
  have hc := negExposure_log_window_charge hμ.le hZ hτ hτσ hσ k hfirst hnext
    (hsmall.trans_lt (by norm_num))
  change Real.log ((1-T*a*Real.exp 1)/((σ-τ)*a))-1 ≤
    negExposure Z k σ-negExposure Z k τ at hc
  have hdT : σ-τ ≤ T := by linarith
  have hratio : (1/2:ℝ)/(T*a) ≤ (1-T*a*Real.exp 1)/((σ-τ)*a) := by
    apply (div_le_div_iff₀ hTa hda).mpr
    have hh := mul_le_mul_of_nonneg_right hdT ha.le
    have hh' := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-T*a*Real.exp 1 by
      change T*a*Real.exp 1 ≤ 1/2 at hsmall
      linarith) hTa.le
    linarith
  have hlog := Real.log_le_log (show 0 < (1/2:ℝ)/(T*a) by positivity) hratio
  rw [show (1/2:ℝ)/(T*a) = (1/(T*a))/2 by ring,
    Real.log_div (show 1/(T*a) ≠ 0 by positivity) (by norm_num : (2:ℝ) ≠ 0)] at hlog
  have hcost : Real.log (1/(T*a)) - (Real.log 2+1) ≤
      negExposure Z k σ-negExposure Z k τ := by linarith
  exact (mul_le_mul_of_nonneg_left hcost (pow_nonneg (Real.sqrt_nonneg _) _)).trans
    (hits_physical_window hZ hE hτ hτσ.le hσ k)

/-- Any fixed compact subinterval is eventually passed by all first hits:
the earlier exposures are bounded by vanishing initial negative parts. -/
theorem firstExposureHits_tendsto {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {N : ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ n, FirstExposureHit Z T (N+n) (τ n)) :
    Tendsto τ atTop (𝓝 T) := by
  apply tendsto_order.2
  constructor
  · intro S hST
    by_cases hS : 0 ≤ S
    · have hZs := hits_onClosed hZ hST
      have hc : ContinuousOn Z (Icc 0 S) := fun t ht => (hZs t ht).continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      have hM0 : 0 ≤ M := (norm_nonneg (Z 0)).trans (hM 0 ⟨le_rfl,hS⟩)
      have hExp : ∀ t ∈ Icc 0 S, ∀ k, negExposure Z k t ≤ M*S := by
        intro t ht k
        have hN := hits_neg_continuous hc k
        have hI : IntervalIntegrable (fun s => negPart (Z s) k) MeasureTheory.volume 0 t :=
          (hN.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on ht.1 hI
          (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 t :
            IntervalIntegrable (fun _ : ℝ => M) MeasureTheory.volume 0 t)
          (fun s hs => (show negPart (Z s) k ≤ ‖Z s‖ from
            max_le ((neg_le_abs _).trans (abs_apply_le (Z s) k)) (norm_nonneg _)).trans
            (hM s (Icc_subset_Icc_right ht.2 hs)))
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        exact hmono.trans ((mul_le_mul_of_nonneg_right ht.2 hM0).trans_eq (mul_comm S M))
      let D : ℝ := T * Real.exp (M*S)
      have hD : 0 < D := mul_pos hT (Real.exp_pos _)
      obtain ⟨K, hK⟩ := eventually_atTop.1
        (hits_negPart_eventually_lt (Z 0) (show 0 < 1/D by positivity))
      refine eventually_atTop.2 ⟨K+1, fun n hn => ?_⟩
      by_contra! ht
      have htn := (hτ n).1
      obtain ⟨j,hj⟩ : ∃ j : ℕ, N+n = j+1 := ⟨N+n-1, by omega⟩
      have hrec := negExposure_recurrence hμ htn.1 htn.2.le (hits_onClosed hZ htn.2) j
      have hone : negExposure Z (j+1) (τ n) = 1 := by rw [← hj]; exact (hτ n).2.1
      rw [hone, ← hj] at hrec
      have hcomp := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hExp (τ n) ⟨htn.1,ht⟩ j))
        (mul_nonneg hT.le (show 0 ≤ negPart (Z 0) (N+n) from le_max_right _ _))
      have hsmall := (lt_div_iff₀ hD).mp (hK (N+n) (by omega))
      dsimp [D] at hsmall
      have hle := hrec.trans hcomp
      nlinarith
    · exact Filter.Eventually.of_forall (fun n => (lt_of_not_ge hS).trans_le (hτ n).1.1)
  · intro S hTS
    exact Filter.Eventually.of_forall (fun n => (hτ n).1.2.trans hTS)

/-- At a finite-time unbounded critical norm, all sufficiently high initial
negative parts are strictly positive and their geometric-weighted logarithms
are summable. Finite initial entries do not affect the series criterion. -/
theorem weighted_log_summable_of_unbounded {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    (∃ N : ℕ, ∀ k ≥ N, 0 < negPart (Z 0) (k+1)) ∧
      Summable (fun k : ℕ => (Real.sqrt μ)^k * Real.log (1/(T*negPart (Z 0) (k+1)))) := by
  obtain ⟨N, τ, hτ⟩ := firstExposureHits_of_unbounded hμ hμ1.le hT hZ hunbd
  obtain ⟨E, hE0, hE⟩ := preterminal_negPart_physical hμ hμ1.le hZ
  refine ⟨⟨N, fun k hk => ?_⟩, ?_⟩
  · have heq : N + (k-N) = k := Nat.add_sub_of_le hk
    simpa [heq] using (hτ (k-N)).1
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r < 1 := by
    dsimp [r]
    simpa using Real.sqrt_lt_sqrt hμ.le hμ1
  let C := Real.log 2 + 1
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one
  let L : ℕ → ℝ := fun n => Real.log (1/(T*negPart (Z 0) (N+n+1)))
  have hp : 0 < r^N := pow_pos hr _
  have hL : ∀ n, 0 ≤ L n := by
    intro n
    let a := negPart (Z 0) (N+n+1)
    have ha : 0 < a := (hτ n).1
    have hTa := mul_pos hT ha
    have hexp : (1:ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num)
    have hl := mul_le_mul_of_nonneg_left hexp hTa.le
    have hsmall : T*a*Real.exp 1 ≤ 1/2 := (hτ n).2.1
    change 0 ≤ Real.log (1/(T*a))
    apply Real.log_nonneg
    apply (le_div_iff₀ hTa).mpr
    nlinarith
  have hcharge : ∀ n, r^n*(L n-C) ≤ (E/r^N)*(τ (n+1)-τ n) := by
    intro n
    have hu := (hτ n).2.2.1
    have hv := (hτ (n+1)).2.2.1
    have hv' : negExposure Z (N+n+1) (τ (n+1)) = 1 :=
      by simpa [Nat.add_assoc] using hv.2.1
    have h := firstHit_weighted_charge hμ hT hZ hE hu.1.1 (hτ n).2.2.2 hv.1.2
      (N+n) hu.2.1 hv' (hτ n).1 (hτ n).2.1
    change r^(N+n)*(L n-C) ≤ E*(τ (n+1)-τ n) at h
    rw [pow_add] at h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).mpr
    nlinarith only [h]
  have hs := summable_geometric_window_charges hr.le hr1 hC
    (div_nonneg hE0 hp.le) τ L (fun n => (hτ n).2.2.1.1.2.le) hL hcharge
  have hTail : Summable (fun n => r^(N+n)*L n) := by
    simpa [pow_add, mul_assoc] using hs.mul_left (r^N)
  apply (summable_nat_add_iff N).mp
  simpa [L, r, Nat.add_comm N] using hTail

/-- If the weighted log condition fails, the preterminal solution extends
strictly beyond the proposed finite endpoint. -/
theorem extend_of_weighted_log_nonsummable {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hnonsummable : ¬ Summable (fun k : ℕ =>
      (Real.sqrt μ)^k * Real.log (1/(T*negPart (Z 0) (k+1))))) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F μ (W t)) (Icc 0 S) t := by
  have hb : ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M := by
    by_contra h
    exact hnonsummable (weighted_log_summable_of_unbounded hμ hμ1 hT hZ h).2
  obtain ⟨M, hM⟩ := hb
  exact extend_of_preterminal_norm_bound hμ.le hμ1.le hT hZ hM

end Obukhov

