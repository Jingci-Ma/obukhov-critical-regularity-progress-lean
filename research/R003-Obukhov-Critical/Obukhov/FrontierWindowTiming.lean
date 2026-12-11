import Obukhov.LocalizedPreheating
import Obukhov.ExposureSummability
import Obukhov.FrozenAhead

open Filter Set
open scoped Topology

noncomputable section

namespace Obukhov

private lemma firstWindow_initial_tail_small (z : L2) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ k ≥ N, (∑' j : ℕ, (z (j+k))^2) < η := by
  have h := (summable_sq z).hasSum.tendsto_sum_nat
  have h' : ∀ᶠ n : ℕ in atTop, (∑' k, z k ^ 2) - η < ∑ k ∈ Finset.range n, z k ^ 2 :=
    h.eventually (eventually_gt_nhds (sub_lt_self _ hη))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h'
  refine ⟨N, fun k hk => ?_⟩
  have hs := (summable_sq z).sum_add_tsum_nat_add k
  linarith [hN k hk]

/-- A squared bound from the normalized initial critical tail implies uniform
amplitude smallness over all sufficiently high shells. -/
private lemma negPart_le_of_tail_square {z w : L2} {η : ℝ} (hη : 0 ≤ η)
    {j : ℕ} (hs : (w j)^2 ≤ Real.exp 2 * (∑' m : ℕ, (z (m+j))^2))
    (hc : (∑' m : ℕ, (z (m+j))^2) ≤ η^2 / Real.exp 2) :
    negPart w j ≤ η := by
  have hw : (w j)^2 ≤ η^2 := hs.trans
    (by
      have h := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg 2)
      rwa [mul_div_cancel₀ _ (Real.exp_ne_zero _)] at h)
  refine max_le ?_ hη
  apply le_of_sq_le_sq' hη
  rw [neg_sq]
  exact hw

/-- On first-hit windows with a far tail controlled by the initial critical
tail, any flip of the predecessor leaves at least half of the remaining
terminal time at the end of that window. -/
theorem firstHit_postflip_clock_of_tail_control {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    {N : ℕ} {τ : ℕ → ℝ}
    (hfirst : ∀ n, FirstExposureHit Z T (N+n) (τ n))
    (hcold : ∀ n, ∀ j ≥ N+n+2,
      (Z (τ (n+1)) j)^2 ≤ Real.exp 2 * (∑' m : ℕ, (Z 0 (m+j))^2)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s ∈ Icc (τ n) (τ (n+1)),
      0 ≤ Z s (N+n) → τ (n+1)-s ≤ T-τ (n+1) := by
  let ε : ℝ := 1 / (2*T)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεT : ε*T < 1 := by
    dsimp [ε]
    have h : 1 / (2*T) * T = (1/2:ℝ) := by field_simp [hT.ne']
    linarith
  obtain ⟨n₀, hn₀⟩ := firstWindow_initial_tail_small (Z 0)
    (show 0 < ε^2 / Real.exp 2 by positivity)
  refine ⟨n₀, fun n hn s hs hflip => ?_⟩
  have hv := (hfirst (n+1)).1
  have hcap : negExposure Z (N+n+1) (τ (n+1)) ≤ 1 :=
    by simpa [Nat.add_assoc] using (hfirst (n+1)).2.1.le
  exact postflip_remaining_time_bound hμ hμ1 hZ hunbd
    ((hfirst n).1.1.trans hs.1) hs.2 hv.2 hflip hε.le hεT
    (fun j hj => negPart_le_of_tail_square hε.le (hcold n j hj) (hn₀ j (by omega)).le) hcap

/-- Actual late first-hit windows on any putative finite-time unbounded
trajectory satisfy the post-flip clock constraint. -/
theorem eventual_firstHit_postflip_clock {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ N : ℕ, ∃ τ : ℕ → ℝ,
      (∀ n, FirstExposureHit Z T (N+n) (τ n)) ∧ StrictMono τ ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s ∈ Icc (τ n) (τ (n+1)),
        0 ≤ Z s (N+n) → τ (n+1)-s ≤ T-τ (n+1) := by
  obtain ⟨N, τ, hτ⟩ := firstExposureHits_of_unbounded hμ hμ1 hT hZ hunbd
  have hfirst : ∀ n, FirstExposureHit Z T (N+n) (τ n) := fun n => (hτ n).2.2.1
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun n => (hτ n).2.2.2
  refine ⟨N, τ, hfirst, hmono, firstHit_postflip_clock_of_tail_control hμ hμ1 hT hZ hunbd hfirst ?_⟩
  intro n j hj
  have ht : τ (n+1) ∈ Icc (τ n) (τ (n+1)) :=
    ⟨(hτ n).2.2.2.le, le_rfl⟩
  have hp := firstExposureHits_frozen_coord hμ.le hμ1 hZ hfirst hmono n ht j hj
  have hc := frozenTailEnergy_le_critical_tail hμ.le hμ1 j (Z 0)
  exact hp.trans (mul_le_mul_of_nonneg_left (by simpa [Nat.add_comm j] using hc) (Real.exp_nonneg _))

end Obukhov
