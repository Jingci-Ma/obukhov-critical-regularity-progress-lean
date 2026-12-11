import Obukhov.TerminalLogBounds

/-! A scalar discrete clock obstruction for a logarithmic blow-up envelope. -/

open Filter

noncomputable section

namespace Obukhov

/-- An eventually affine-bounded clock tending to infinity cannot pay a unit
linear cost at each step unless the product of the rate coefficient and the
clock slope is at least one. -/
theorem one_le_mul_of_eventual_linear_clock
    {L : ℕ → ℝ} {A B D K c : ℝ}
    (hA : 0 < A) (hc : 0 ≤ c) (hL : Tendsto L atTop atTop)
    (hupper : ∀ᶠ n : ℕ in atTop, L n ≤ A*(n:ℝ)+D)
    (hstep : ∀ᶠ n : ℕ in atTop,
      0 ≤ c*L (n+1)+B ∧
      L n-K ≤ (c*L (n+1)+B)*(L (n+1)-L n)) :
    1 ≤ c*A := by
  by_contra! hbad
  have hchoose : ∃ d : ℝ, A < d ∧ c*d < 1 := by
    rcases eq_or_lt_of_le hc with hzero | hcpos
    · subst c
      exact ⟨A+1, by linarith, by norm_num⟩
    · have hAinv : A < 1/c := (lt_div_iff₀ hcpos).mpr (by simpa [mul_comm] using hbad)
      let d := (A+1/c)/2
      have hd1 : d < 1/c := by dsimp [d]; linarith
      have he := mul_lt_mul_of_pos_left hd1 hcpos
      have hi : c*(1/c) = 1 := by field_simp
      exact ⟨d, by dsimp [d]; linarith, hi ▸ he⟩
  obtain ⟨d,hdA,hdc⟩ := hchoose
  have hd : 0 < d := hA.trans hdA
  have hcden : 0 < 1-c*d := sub_pos.mpr hdc
  have hlarge : ∀ᶠ n : ℕ in atTop, (K+d*(c*d+B))/(1-c*d) < L n :=
    hL.eventually (eventually_gt_atTop _)
  have hinc : ∀ᶠ n : ℕ in atTop, d < L (n+1)-L n := by
    filter_upwards [hlarge,hstep] with n hlarge' hn
    by_contra! hsmall
    have hbound : c*L (n+1)+B ≤ c*(L n+d)+B := by
      have hh : L (n+1) ≤ L n+d := by linarith
      exact add_le_add_right (mul_le_mul_of_nonneg_left hh hc) B
    have hrhs : (c*L (n+1)+B)*(L (n+1)-L n) ≤ d*(c*(L n+d)+B) := by
      calc
        _ ≤ (c*L (n+1)+B)*d := mul_le_mul_of_nonneg_left hsmall hn.1
        _ = d*(c*L (n+1)+B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbound hd.le
    have hh := (div_lt_iff₀ hcden).mp hlarge'
    nlinarith only [hn.2.trans hrhs,hh]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hinc.and hupper)
  have hgrow (n : ℕ) : L N + d*(n:ℝ) ≤ L (N+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnext := (hN (N+n) (by omega)).1
      rw [Nat.cast_succ, Nat.add_succ]
      linarith only [hnext,ih]
  have hcontra (n : ℕ) : (d-A)*(n:ℝ) ≤ A*(N:ℝ)+D-L N := by
    have hh := (hN (N+n) (by omega)).2
    rw [Nat.cast_add] at hh
    nlinarith only [hh,hgrow n]
  obtain ⟨n,hn⟩ := exists_nat_gt ((A*(N:ℝ)+D-L N)/(d-A))
  have hh := (div_lt_iff₀ (sub_pos.mpr hdA)).mp hn
  nlinarith only [hh,hcontra n]

end Obukhov
