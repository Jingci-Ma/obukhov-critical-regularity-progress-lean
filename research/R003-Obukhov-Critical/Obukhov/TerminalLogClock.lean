import Obukhov.TerminalLogBounds
import Obukhov.WeightedExposureBridge

/-! Finite collections of first-hit windows have an aggregate logarithmic
cost. No improper integral or asymptotic blow-up classification is used. -/

open Set
open scoped BigOperators

noncomputable section

namespace Obukhov

/-- A finite family of first-hit windows imposes an n-log-n lower bound
on the total exposure, which an upper inverse-clock coefficient must pay. -/
theorem finite_firstHit_log_clock_cost {μ T S M : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    (hS : 0 < S) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {N n : ℕ} (hn : 0 < n) {τ : ℕ → ℝ} (hτm : StrictMono τ)
    (hτ : ∀ j, FirstExposureHit Z T (N+j) (τ j))
    (hpos : ∀ j, 0 < negPart (Z 0) (N+j+1))
    (hsmall : ∀ j, T * negPart (Z 0) (N+j+1) * Real.exp 1 ≤ 1/2)
    (hseeds : ∑ j ∈ Finset.range n, (negPart (Z 0) (N+j+1))^2 ≤ S)
    (hbnd : ∀ t ∈ Icc (τ 0) (τ n), ∀ k : ℕ, (T-t) * negPart (Z t) k ≤ M) :
    ((n:ℝ)/2) * Real.log ((n:ℝ)/S) -
      (n:ℝ) * (Real.log T + Real.log 2 + 1) ≤
      M * (Real.log (T-τ 0) - Real.log (T-τ n)) := by
  let a : ℕ → ℝ := fun j => negPart (Z 0) (N+j+1)
  let L : ℕ → ℝ := fun j => Real.log (1/(a j))
  let D := Real.log T + Real.log 2 + 1
  let U : ℕ → ℝ := fun j => Real.log (T-τ j)
  have hlow := sum_log_inv_ge_of_sum_sq_le hn hS a (fun j _ => hpos j) hseeds
  have hpt : ∀ j ∈ Finset.range n, L j-D ≤ M*(U j - U (j+1)) := by
    intro j hj
    have htu := (hτ j).1
    have htv := (hτ (j+1)).1
    have hstep := hτm (Nat.lt_succ_self j)
    have hnxt : negExposure Z (N+j+1) (τ (j+1)) = 1 := by
      simpa [Nat.add_assoc] using (hτ (j+1)).2.1
    have hlow' := firstHit_horizon_cost hμ hT hZ htu.1 hstep htv.2 (N+j)
      (hτ j).2.1 hnxt (hpos j) (hsmall j)
    have hhigh := negExposure_window_le_log_clock hZ htu.1 hstep.le htv.2 (N+j)
      (fun t ht => hbnd t ⟨(hτm.monotone (Nat.zero_le j)).trans ht.1,
        ht.2.trans (hτm.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩ (N+j))
    have hlog : Real.log (1/(T*a j)) = L j-Real.log T := by
      dsimp [L]
      rw [one_div, Real.log_inv, Real.log_mul hT.ne' (ne_of_gt (hpos j)), one_div, Real.log_inv]
      ring
    change Real.log (1/(T*a j)) - (Real.log 2+1) ≤ _ at hlow'
    rw [hlog] at hlow'
    dsimp [D, U]
    linarith
  have htelescope (m : ℕ) : ∑ j ∈ Finset.range m, (U j-U (j+1)) = U 0-U m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htelescope n] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  change _ - (n:ℝ)*D ≤ _ 
  exact (sub_le_sub_right hlow _).trans hs

end Obukhov
