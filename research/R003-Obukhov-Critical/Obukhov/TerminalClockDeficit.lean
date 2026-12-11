import Obukhov.TerminalLogBounds

/-! The discrete clock obstruction at the exact limiting slope. -/

open Filter

noncomputable section

namespace Obukhov

/-- Even at the exact nominal slope, a diverging additional charge
forces steps larger than that slope, incompatible with an unbounded
deficit below the affine ceiling. -/
theorem false_of_eventual_critical_clock_deficit
    {L F G : ℕ → ℝ} {A B D c : ℝ}
    (hA : 0 < A) (hc : 0 ≤ c) (hcritical : c*A = 1)
    (hF : Tendsto F atTop atTop) (hG : Tendsto G atTop atTop)
    (hupper : ∀ᶠ n : ℕ in atTop, L n+G n ≤ A*(n:ℝ)+D)
    (hstep : ∀ᶠ n : ℕ in atTop,
      0 ≤ c*L (n+1)+B ∧
      L n+F n ≤ (c*L (n+1)+B)*(L (n+1)-L n)) :
    False := by
  have hlarge : ∀ᶠ n : ℕ in atTop, A*(c*A+B) < F n :=
    hF.eventually (eventually_gt_atTop _)
  have hinc : ∀ᶠ n : ℕ in atTop, A < L (n+1)-L n := by
    filter_upwards [hlarge,hstep] with n hF' hn
    by_contra! hsmall
    have hbound : c*L (n+1)+B ≤ c*(L n+A)+B := by
      have hh : L (n+1) ≤ L n+A := by linarith
      exact add_le_add_right (mul_le_mul_of_nonneg_left hh hc) B
    have hrhs : (c*L (n+1)+B)*(L (n+1)-L n) ≤ L n + A*(c*A+B) := by
      calc
        _ ≤ (c*L (n+1)+B)*A := mul_le_mul_of_nonneg_left hsmall hn.1
        _ = A*(c*L (n+1)+B) := by ring
        _ ≤ A*(c*(L n+A)+B) := mul_le_mul_of_nonneg_left hbound hA.le
        _ = (c*A)*L n+A*(c*A+B) := by ring
        _ = _ := by rw [hcritical,one_mul]
    linarith only [hn.2.trans hrhs,hF']
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hinc.and hupper)
  have hgrow (n : ℕ) : L N + A*(n:ℝ) ≤ L (N+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnext := (hN (N+n) (by omega)).1
      rw [Nat.cast_succ, Nat.add_succ]
      linarith only [hnext,ih]
  have hcap (n : ℕ) : G (N+n) ≤ A*(N:ℝ)+D-L N := by
    have hh := (hN (N+n) (by omega)).2
    rw [Nat.cast_add] at hh
    linarith only [hh,hgrow n]
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (hG.eventually (eventually_gt_atTop (A*(N:ℝ)+D-L N)))
  exact (hM (N+M) (by omega)).not_ge (hcap M)

end Obukhov
