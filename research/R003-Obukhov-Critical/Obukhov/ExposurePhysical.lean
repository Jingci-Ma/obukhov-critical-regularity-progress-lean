import Obukhov.ExposureContinuation

/-! The initial-sign Lyapunov estimate gives a geometric bound uniform in time. -/

open Set

noncomputable section

namespace Obukhov

private lemma exposure_runLen_le (z : ℕ → ℝ) (k : ℕ) : runLen z k ≤ k := by
  induction k with
  | zero => simp [runLen]
  | succ k ih =>
    by_cases h : z k < 0
    · rw [runLen_neg h]; exact Nat.succ_le_succ ih
    · rw [runLen_of_nonneg (not_lt.mp h)]; exact Nat.zero_le _

/-- A geometric shell weight times negative amplitude is controlled uniformly by the
initial critical norm, even on a half-open time interval. -/
theorem preterminal_negPart_physical {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ Ico 0 T, ∀ k, (Real.sqrt μ)^k * negPart (Z t) k ≤ E := by
  refine ⟨‖Z 0‖, norm_nonneg _, ?_⟩
  intro t ht k
  have hclosed : ∀ s ∈ Icc 0 t, HasDerivWithinAt Z (F μ (Z s)) (Icc 0 t) s :=
    fun s hs => (hZ s ⟨hs.1, hs.2.trans_lt ht.2⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩)
  have hsite := site_bound hμ.le hμ1 ht.1 hclosed t ⟨ht.1, le_rfl⟩ k
  have hw : μ ^ k ≤ μ ^ runLen (Z 0) k :=
    pow_le_pow_of_le_one hμ.le hμ1 (exposure_runLen_le (Z 0) k)
  have hneg : negPart (Z t) k ≤ |Z t k| :=
    max_le (neg_le_abs _) (abs_nonneg _)
  have hnegsq : (negPart (Z t) k)^2 ≤ (Z t k)^2 := by
    calc
      _ ≤ |Z t k|^2 := pow_le_pow_left₀ (le_max_right _ _) hneg 2
      _ = _ := sq_abs _
  apply le_of_sq_le_sq' (norm_nonneg _)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hμ.le]
  exact (mul_le_mul_of_nonneg_left hnegsq (pow_nonneg hμ.le _)).trans
    ((mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans hsite)

end Obukhov
