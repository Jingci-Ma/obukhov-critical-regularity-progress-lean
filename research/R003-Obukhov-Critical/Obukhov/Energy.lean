import Obukhov.Basic

/-!
# The `ℓ²` (critical-norm) identity

`⟪z, F_μ z⟫ = (μ - 1) Σ_k z_k z_{k+1}^2`, hence `d/dt ‖Z‖² = -2(1-μ) Σ Z_k Z_{k+1}^2`
along solutions.
-/

open scoped InnerProductSpace

noncomputable section

namespace Obukhov

lemma summable_mul_sq_succ (z : L2) : Summable (fun k => z k * z (k + 1) ^ 2) := by
  refine Summable.of_norm_bounded ((summable_sq_succ z).mul_left ‖z‖) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (z (k + 1)))]
  exact mul_le_mul_of_nonneg_right (abs_apply_le z k) (sq_nonneg _)

lemma summable_prev_mul_sq (z : L2) : Summable (fun k => prev z k * z k ^ 2) := by
  rw [← summable_nat_add_iff 1]
  simpa using summable_mul_sq_succ z

lemma inner_F (μ : ℝ) (z : L2) :
    ⟪z, F μ z⟫_ℝ = (μ - 1) * ∑' k, z k * z (k + 1) ^ 2 := by
  rw [lp.inner_eq_tsum]
  simp only [RCLike.inner_apply, conj_trivial, F_apply]
  have e : ∀ k, (μ * z (k + 1) ^ 2 - prev z k * z k) * z k
      = μ * (z k * z (k + 1) ^ 2) - prev z k * z k ^ 2 := fun k => by ring
  simp only [e]
  rw [((summable_mul_sq_succ z).mul_left μ).tsum_sub (summable_prev_mul_sq z),
    tsum_mul_left, (summable_prev_mul_sq z).tsum_eq_zero_add]
  simp only [prev_zero, zero_mul, prev_succ, zero_add]
  ring

/-- If every coordinate satisfies `-z_k ≤ Λ` then `⟪z, F z⟫ ≤ Λ ‖z‖²` (for `0 ≤ μ ≤ 1`). -/
lemma inner_F_le (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : L2) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hneg : ∀ k, -z k ≤ Λ) : ⟪z, F μ z⟫_ℝ ≤ Λ * ‖z‖ ^ 2 := by
  rw [inner_F]
  have hs := summable_mul_sq_succ z
  have h1 : ∑' k, (-(z k * z (k + 1) ^ 2)) ≤ ∑' k, Λ * z (k + 1) ^ 2 :=
    Summable.tsum_le_tsum (fun k => by
      have := hneg k
      nlinarith [sq_nonneg (z (k + 1))]) hs.neg ((summable_sq_succ z).mul_left Λ)
  rw [tsum_neg, tsum_mul_left] at h1
  have h2 := tsum_sq_succ_le z
  have h3 : Λ * ∑' k, z (k + 1) ^ 2 ≤ Λ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hΛ
  have h4 : 0 ≤ Λ * ‖z‖ ^ 2 := by positivity
  set S := ∑' k, z k * z (k + 1) ^ 2
  -- (μ-1) S = (1-μ)(-S) ≤ (1-μ) Λ ‖z‖² ≤ Λ ‖z‖²
  nlinarith

end Obukhov
