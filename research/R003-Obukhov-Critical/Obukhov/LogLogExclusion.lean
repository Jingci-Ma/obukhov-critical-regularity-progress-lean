import Obukhov.TerminalAsymptotics
import Obukhov.TerminalLogTrajectory

/-! A quantitative refinement of Type-I exclusion by summing the logarithmic
exposure charges and using the initial square-summability. -/

open Filter Set
open scoped Topology

noncomputable section

namespace Obukhov

/-- The coefficient of log-log growth allowed by any pointwise upper
envelope for finite-time unboundedness is bounded away from zero. Here
A = -log(sqrt μ), so c*A ≥ 1/2 is c ≥ 1/|log μ|. -/
theorem half_le_loglog_coefficient_of_unbounded {μ T c B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hc : 0 ≤ c)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k : ℕ, (T-t)*negPart (Z t) k ≤
      c*Real.log (1 + max 0 (-Real.log (T-t))) + B) :
    (1/2:ℝ) ≤ c * (-Real.log (Real.sqrt μ)) := by
  obtain ⟨N,τ,E,hE,hmono,hfirst,hpos,hsmall,hphys⟩ :=
    exists_terminal_log_clock_data hμ hμ1 hT hZ hunbd
  let Q := Real.sqrt μ
  have hQ : 0 < Q := Real.sqrt_pos.mpr hμ
  have hQ1 : Q < 1 := by
    dsimp [Q]
    simpa using Real.sqrt_lt_sqrt hμ.le hμ1
  let A := -Real.log Q
  have hA : 0 < A := neg_pos.mpr (Real.log_neg hQ hQ1)
  let f : ℕ → ℝ := fun j => (negPart (Z 0) (N+j+1))^2
  let S := (∑' j, f j)+1
  have hf := summable_negPart_sq_seed (Z 0) N
  have hS : 0 < S := add_pos_of_nonneg_of_pos (tsum_nonneg (fun _ => sq_nonneg _)) zero_lt_one
  let κ := (1+max 0 (Real.log E))/A
  have hκ : 0 < κ := div_pos (by positivity) hA
  let B₀ := max 0 (B + c*Real.log A)
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  let B₁ := |Real.log (T-τ 0)| + max 0 (Real.log E)
  let D := Real.log T + Real.log 2 + 1
  apply half_le_of_eventual_log_product hS hA hκ hc (B := B₀) (B' := B₁) (D := D)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : (0:ℝ) ≤ n := by positivity
  have htn := (hfirst n).1
  have hR : 0 < T-τ n := sub_pos.mpr htn.2
  have hr := remaining_log_le_of_geometric hQ hE hR (hphys n)
  have hr' : -Real.log (T-τ n) ≤ A*(n:ℝ) + max 0 (Real.log E) :=
    hr.trans (add_le_add_left (le_max_right _ _) _)
  let M := c*Real.log ((n:ℝ)+κ)+B₀
  have hM : 0 ≤ M := by
    have harg : (1:ℝ) ≤ (n:ℝ)+κ := by linarith only [hn1,hκ]
    exact add_nonneg (mul_nonneg hc (Real.log_nonneg harg)) hB₀
  have hbound' : ∀ t ∈ Icc (τ 0) (τ n), ∀ k : ℕ,
      (T-t)*negPart (Z t) k ≤ M := by
    intro t ht k
    have ht0 := ((hfirst 0).1.1).trans ht.1
    have htT := ht.2.trans_lt htn.2
    have hs := hbound t ⟨ht0,htT⟩ k
    have hR' : T-τ n ≤ T-t := sub_le_sub_left ht.2 T
    have hl := Real.log_le_log hR hR'
    have hmax : max 0 (-Real.log (T-t)) ≤ A*(n:ℝ) + max 0 (Real.log E) := by
      apply max_le
      · exact add_nonneg (mul_nonneg hA.le hnp) (le_max_left _ _)
      · exact (neg_le_neg hl).trans hr'
    have heq : A*((n:ℝ)+κ) = 1 + (A*(n:ℝ) + max 0 (Real.log E)) := by
      dsimp [κ]
      field_simp [hA.ne']
      ring
    have hh : 1 + max 0 (-Real.log (T-t)) ≤ A*((n:ℝ)+κ) := by
      rw [heq]
      exact add_le_add_left hmax 1
    have hlog := Real.log_le_log (by positivity : 0 < 1 + max 0 (-Real.log (T-t))) hh
    rw [Real.log_mul hA.ne' (by positivity : (n:ℝ)+κ ≠ 0)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hc
    have hB := le_max_right 0 (B+c*Real.log A)
    dsimp [M]
    linarith only [hs,hmul,hB]
  have hseeds : (∑ j ∈ Finset.range n, (negPart (Z 0) (N+j+1))^2) ≤ S :=
    (hf.sum_le_tsum (Finset.range n) (fun j _ => show 0 ≤ f j from sq_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hcost := finite_firstHit_log_clock_cost hμ hT hS hZ hn0 hmono hfirst hpos hsmall hseeds hbound'
  have hclock : Real.log (T-τ 0) - Real.log (T-τ n) ≤ A*(n:ℝ)+B₁ := by
    have hstart := le_abs_self (Real.log (T-τ 0))
    dsimp [B₁]
    linarith only [hr',hstart]
  rw [mul_comm D (n:ℝ)]
  exact hcost.trans (mul_le_mul_of_nonneg_left hclock hM)

/-- Any coefficient below the logarithmic threshold, even with an arbitrary
additive constant and even when asserted only near the terminal time, is
violated by an unbounded critical solution. -/
theorem exists_loglog_negPart_violation {μ T s c B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    (hc : 0 ≤ c) (hsmall : c * (-Real.log (Real.sqrt μ)) < 1/2)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ t ∈ Ico s T, ∃ k : ℕ, c*Real.log (1+max 0 (-Real.log (T-t))) + B <
      (T-t)*negPart (Z t) k := by
  by_contra! hbound
  have hT := hs.1.trans_lt hs.2
  have hZc : ContinuousOn Z (Icc 0 s) := by
    intro t ht
    exact ((hZ t ⟨ht.1,ht.2.trans_lt hs.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hs.2⟩)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  have hglob : ∀ t ∈ Ico 0 T, ∀ k : ℕ,
      (T-t)*negPart (Z t) k ≤ c*Real.log (1+max 0 (-Real.log (T-t))) + max B (T*M) := by
    intro t ht k
    by_cases ht' : s ≤ t
    · exact (hbound t ⟨ht',ht.2⟩ k).trans (add_le_add_left (le_max_left _ _) _)
    have hs' : t ≤ s := (not_le.mp ht').le
    have hpart : negPart (Z t) k ≤ M :=
      (max_le ((neg_le_abs _).trans (abs_apply_le (Z t) k)) (norm_nonneg _)).trans
        (hM t ⟨ht.1,hs'⟩)
    have hprod := mul_le_mul (show T-t ≤ T by linarith [ht.1]) hpart
      (show 0 ≤ negPart (Z t) k from le_max_right _ _) hT.le
    have hlog : 0 ≤ Real.log (1+max 0 (-Real.log (T-t))) :=
      Real.log_nonneg (le_add_of_nonneg_right (le_max_left _ _))
    exact (hprod.trans (le_max_right _ _)).trans
      (le_add_of_nonneg_left (mul_nonneg hc hlog))
  exact (not_le_of_gt hsmall)
    (half_le_loglog_coefficient_of_unbounded hμ hμ1 hT hc hZ hunbd hglob)

end Obukhov
