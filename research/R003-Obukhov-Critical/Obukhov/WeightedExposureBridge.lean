import Obukhov.ExposureSummability

/-! From a proper spacetime bound to summability along disjoint first-hit windows. -/

open Set
open scoped BigOperators

noncomputable section

namespace Obukhov

theorem firstHit_horizon_cost {μ T τ σ : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hτ : 0 ≤ τ) (hτσ : τ < σ) (hσ : σ < T) (k : ℕ)
    (hfirst : negExposure Z k τ = 1) (hnext : negExposure Z (k+1) σ = 1)
    (hpos : 0 < negPart (Z 0) (k+1))
    (hsmall : T * negPart (Z 0) (k+1) * Real.exp 1 ≤ 1/2) :
    Real.log (1/(T*negPart (Z 0) (k+1))) - (Real.log 2+1) ≤
      negExposure Z k σ-negExposure Z k τ := by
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
  exact hcost

private lemma weightedExposure_interval_bound {μ T u v m : ℝ}
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {P : ℝ → ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ)
    (hPc : ContinuousOn P (Icc 0 v))
    (hpoint : ∀ s ∈ Icc u v, m * negPart (Z s) k ≤ 1 + P s) :
    m * (negExposure Z k v - negExposure Z k u) ≤ v-u + (∫ s in u..v, P s) := by
  have hc : ContinuousOn Z (Icc 0 v) := fun s hs =>
    ((hZ s ⟨hs.1, hs.2.trans_lt hv⟩).mono
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hv⟩)).continuousWithinAt
  have hn : ContinuousOn (fun s => negPart (Z s) k) (Icc 0 v) := by
    unfold negPart
    have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    have hneg := ((coord k).continuous.comp_continuousOn hc).neg
    exact hmax.comp_continuousOn (hneg.prodMk continuousOn_const)
  have h0u : IntervalIntegrable (fun s => negPart (Z s) k) MeasureTheory.volume 0 u :=
    (hn.mono (by rw [uIcc_of_le hu]; exact Icc_subset_Icc_right huv)).intervalIntegrable
  have huv' : IntervalIntegrable (fun s => negPart (Z s) k) MeasureTheory.volume u v :=
    (hn.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu le_rfl)).intervalIntegrable
  have hI : IntervalIntegrable P MeasureTheory.volume u v :=
    (hPc.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu le_rfl)).intervalIntegrable
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume u v :=
    continuous_const.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on huv (huv'.const_mul (m))
    (hconst.add hI) hpoint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hconst hI,
    intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  unfold negExposure
  rw [← intervalIntegral.integral_add_adjacent_intervals h0u huv', add_sub_cancel_left]
  exact hmono

/-- Summability at any weight with a dominating spacetime integral. The
domination need only be linear in the shell amplitude; for a quadratic energy,
use the elementary inequality x ≤ 1 + x². -/
theorem weighted_log_summable_of_window_budget {μ T B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    (ω : ℕ → ℝ) (hω0 : ∀ k, 0 ≤ ω k) (hω : Summable ω)
    (ε : ℕ → ℝ) (hε : Summable ε) (hε0 : ∀ k, 0 ≤ ε k)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {P : ℝ → ℝ}
    (hPc : ∀ s ∈ Ico 0 T, ContinuousOn P (Icc 0 s))
    (hP0 : ∀ s ∈ Ico 0 T, 0 ≤ P s)
    (hwindow : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v < T → ∀ k : ℕ,
      negExposure Z (k+1) v = 1 →
      ω k * (negExposure Z k v - negExposure Z k u) ≤ v-u + (∫ s in u..v, P s) + ε k)
    (hPB : ∀ s ∈ Ico 0 T, (∫ t in (0 : ℝ)..s, P t) ≤ B)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    Summable (fun k : ℕ => ω k * Real.log (1/(T * negPart (Z 0) (k+1)))) := by
  obtain ⟨N, τ, hτ⟩ := firstExposureHits_of_unbounded hμ hμ1 hT hZ hunbd
  have ht : ∀ n, τ n ∈ Ico 0 T := fun n => (hτ n).2.2.1.1
  have hstep : ∀ n, τ n < τ (n+1) := fun n => (hτ n).2.2.2
  let L : ℕ → ℝ := fun n => Real.log (1/(T * negPart (Z 0) (N+n+1)))
  let C := Real.log 2 + 1
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one
  have hL : ∀ n, 0 ≤ L n := by
    intro n
    let a := negPart (Z 0) (N+n+1)
    have hTa : 0 < T*a := mul_pos hT (hτ n).1
    have hexp : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num)
    have hb := mul_le_mul_of_nonneg_left hexp hTa.le
    have hs : T*a*Real.exp 1 ≤ 1/2 := (hτ n).2.1
    change 0 ≤ Real.log (1/(T*a))
    exact Real.log_nonneg ((le_div_iff₀ hTa).mpr (by nlinarith))
  let J : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, P t
  have hJ0 : 0 ≤ J (τ 0) :=
    intervalIntegral.integral_nonneg (ht 0).1 (fun s hs => hP0 s ⟨hs.1, hs.2.trans_lt (ht 0).2⟩)
  have hcharge : ∀ n, ω (N+n)*(L n-C) ≤
      τ (n+1)-τ n + (J (τ (n+1)) - J (τ n)) + ε (N+n) := by
    intro n
    have hu := ht n
    have hv := ht (n+1)
    have hnext : negExposure Z (N+n+1) (τ (n+1)) = 1 :=
      by simpa [Nat.add_assoc] using (hτ (n+1)).2.2.1.2.1
    have hc := firstHit_horizon_cost hμ hT hZ hu.1 (hstep n) hv.2 (N+n)
      (hτ n).2.2.1.2.1 hnext (hτ n).1 (hτ n).2.1
    have hh := hwindow hu.1 (hstep n).le hv.2 (N+n) hnext
    have h0 : IntervalIntegrable P MeasureTheory.volume 0 (τ n) :=
      (hPc _ hu).intervalIntegrable_of_Icc hu.1
    have h1 : IntervalIntegrable P MeasureTheory.volume (τ n) (τ (n+1)) :=
      ((hPc _ hv).mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc (hstep n).le
    have hJ : (∫ s in τ n..τ (n+1), P s) = J (τ (n+1)) - J (τ n) := by
      have he := intervalIntegral.integral_add_adjacent_intervals h0 h1
      dsimp [J]
      linarith
    rw [hJ] at hh
    exact (mul_le_mul_of_nonneg_left hc (hω0 _)).trans hh
  have hgeo : Summable (fun n : ℕ => ω (N+n)*C + ε (N+n)) := by
    have ht := (summable_nat_add_iff N).2 hω
    have he := (summable_nat_add_iff N).2 hε
    simpa [Nat.add_comm N] using (ht.mul_right C).add he
  have hseries : Summable (fun n : ℕ => ω (N+n)*L n) := by
    refine summable_of_sum_range_le (c := T+B + ∑' n : ℕ, (ω (N+n)*C + ε (N+n)))
      (fun n => mul_nonneg (hω0 _) (hL n)) ?_
    intro m
    let U : ℕ → ℝ := fun n => τ n + J (τ n)
    have he : ∑ n ∈ Finset.range m, (U (n+1)-U n) = U m - U 0 := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    calc
      ∑ n ∈ Finset.range m, ω (N+n)*L n ≤
          ∑ n ∈ Finset.range m, ((U (n+1)-U n) + (ω (N+n)*C + ε (N+n))) := by
        apply Finset.sum_le_sum
        intro n _
        have h := hcharge n
        rw [mul_sub] at h
        dsimp [U]
        linarith
      _ = U m-U 0 + ∑ n ∈ Finset.range m, (ω (N+n)*C + ε (N+n)) := by
        rw [Finset.sum_add_distrib, he]
      _ ≤ T+B + ∑' n : ℕ, (ω (N+n)*C + ε (N+n)) := by
        have hU : U m - U 0 ≤ T+B := by
          dsimp [U, J] at *
          linarith [(ht m).2.le, (ht 0).1, hPB _ (ht m)]
        exact add_le_add hU (hgeo.sum_le_tsum _ (fun n _ => add_nonneg (mul_nonneg (hω0 _) hC) (hε0 _)))
  apply (summable_nat_add_iff N).mp
  simpa [L, Nat.add_comm N] using hseries

theorem weighted_log_summable_of_summable_weights {μ T B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    (ω : ℕ → ℝ) (hω0 : ∀ k, 0 ≤ ω k) (hω : Summable ω)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {P : ℝ → ℝ}
    (hPc : ∀ s ∈ Ico 0 T, ContinuousOn P (Icc 0 s))
    (hP0 : ∀ s ∈ Ico 0 T, 0 ≤ P s)
    (hpoint : ∀ s ∈ Ico 0 T, ∀ k : ℕ, ω k * negPart (Z s) k ≤ 1 + P s)
    (hPB : ∀ s ∈ Ico 0 T, (∫ t in (0 : ℝ)..s, P t) ≤ B)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    Summable (fun k : ℕ => ω k * Real.log (1/(T * negPart (Z 0) (k+1)))) := by
  refine weighted_log_summable_of_window_budget hμ hμ1 hT ω hω0 hω
    (fun _ => 0) (by simpa only [zero_mul] using hω.mul_left (0:ℝ)) (fun _ => le_rfl) hZ hPc hP0 ?_ hPB hunbd
  intro u v hu huv hv k _
  have h := weightedExposure_interval_bound hZ hu huv hv k (hPc v ⟨hu.trans huv, hv⟩)
    (fun t ht => hpoint t ⟨hu.trans ht.1, ht.2.trans_lt hv⟩ k)
  simpa only [add_zero] using h

theorem weighted_log_summable_of_spacetime {μ T q B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hq0 : 0 < q) (hq1 : q < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {P : ℝ → ℝ}
    (hPc : ∀ s ∈ Ico 0 T, ContinuousOn P (Icc 0 s))
    (hP0 : ∀ s ∈ Ico 0 T, 0 ≤ P s)
    (hpoint : ∀ s ∈ Ico 0 T, ∀ k : ℕ, q^k * negPart (Z s) k ≤ 1 + P s)
    (hPB : ∀ s ∈ Ico 0 T, (∫ t in (0 : ℝ)..s, P t) ≤ B)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    Summable (fun k : ℕ => q^k * Real.log (1/(T * negPart (Z 0) (k+1)))) := by
  exact weighted_log_summable_of_summable_weights hμ hμ1 hT
    (fun k : ℕ => q^k) (fun k => pow_nonneg hq0.le k)
    (summable_geometric_of_lt_one hq0.le hq1) hZ hPc hP0 hpoint hPB hunbd


end Obukhov
