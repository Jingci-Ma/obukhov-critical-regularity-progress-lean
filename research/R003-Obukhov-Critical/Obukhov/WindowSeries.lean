import Obukhov.ExposureWindows

open scoped BigOperators

noncomputable section

namespace Obukhov

theorem summable_geometric_window_charges {r C M T : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (τ L : ℕ → ℝ) (hτ : ∀ k, τ k ≤ T) (hL : ∀ k, 0 ≤ L k)
    (hcharge : ∀ k, r^k * (L k - C) ≤ M * (τ (k + 1) - τ k)) :
    Summable (fun k : ℕ => r^k * L k) := by
  have hg : Summable (fun k : ℕ => r^k * C) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right C
  refine summable_of_sum_range_le (c := M * (T - τ 0) + ∑' k : ℕ, r^k * C)
    (fun k => mul_nonneg (pow_nonneg hr0 _) (hL k)) ?_
  intro n
  have htel : ∑ k ∈ Finset.range n, (τ (k + 1) - τ k) = τ n - τ 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    ∑ k ∈ Finset.range n, r^k * L k ≤
        ∑ k ∈ Finset.range n, (M * (τ (k + 1) - τ k) + r^k * C) := by
      apply Finset.sum_le_sum
      intro k _
      have h := hcharge k
      rw [mul_sub] at h
      linarith
    _ = M * (τ n - τ 0) + ∑ k ∈ Finset.range n, r^k * C := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel]
    _ ≤ M * (T - τ 0) + ∑' k : ℕ, r^k * C :=
      add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right (hτ n) _) hM)
        (hg.sum_le_tsum _ (fun k _ => mul_nonneg (pow_nonneg hr0 _) hC))

end Obukhov
