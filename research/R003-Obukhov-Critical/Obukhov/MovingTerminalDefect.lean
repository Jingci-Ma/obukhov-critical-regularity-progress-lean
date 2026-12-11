import Obukhov.TerminalDefectExposure

/-! On any cold moving front, a positive physical defect forces a summable
exponential of the negative excess above the critical linear exposure. -/
open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

private lemma cold_hit_tail_energy_le {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (H : ℕ → ℝ) (hH : Monotone H)
    (hw : Summable fun k : ℕ => (Real.exp (H (k-1)) * Z 0 k)^2)
    {k : ℕ} {t : ℝ} (hhit : VariableExposureHit H Z T k t) :
    frozenTailEnergy μ (k+1) (Z t) ≤
      frozenTailEnergy μ (k+1)
        (⟨fun j => Real.exp (H (j-1))*Z 0 j, (memℓp_two_iff _).mpr hw⟩ : L2) := by
  let W : L2 := ⟨fun j => Real.exp (H (j-1))*Z 0 j, (memℓp_two_iff _).mpr hw⟩
  have hterm (z : L2) : Summable fun n : ℕ => μ^n*(z (k+1+n))^2 := by
    have hs := (summable_nat_add_iff (k+1)).2 (summable_sq z)
    simp only [Nat.add_comm _ (k+1)] at hs
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hμ0 hμ1.le)) hs
  have h := frozenTailEnergy_le_exposure hμ0 hμ1.le hZ hhit.1 k
  rw [hhit.2.1] at h
  refine h.trans ?_
  change frozenTailEnergy μ (k+1) (Z 0) * Real.exp (2*H k) ≤ frozenTailEnergy μ (k+1) W
  unfold frozenTailEnergy
  rw [← tsum_mul_right]
  refine ((hterm (Z 0)).mul_right _).tsum_le_tsum (fun j => ?_) (hterm W)
  change μ^j*(Z 0 (k+1+j))^2*Real.exp (2*H k) ≤
    μ^j*(Real.exp (H (k+1+j-1))*Z 0 (k+1+j))^2
  have hE := Real.exp_le_exp.mpr (show 2*H k ≤ 2*H (k+1+j-1) from
    mul_le_mul_of_nonneg_left (hH (by omega)) (by norm_num))
  have hS : (Real.exp (H (k+1+j-1))*Z 0 (k+1+j))^2 =
      Real.exp (2*H (k+1+j-1))*(Z 0 (k+1+j))^2 := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, two_mul]
  rw [hS]
  exact (mul_le_mul_of_nonneg_left hE (show 0 ≤ μ^j*(Z 0 (k+1+j))^2 from
    mul_nonneg (pow_nonneg hμ0 _) (sq_nonneg _))).trans_eq (by ac_rfl)

/-- If the terminal physical energy has dropped, upper envelopes on
post-activation shell exposures obey a necessary ℓ¹ budget. In particular
the excess over the critical linear exposure cannot be bounded on any
cofinal subsequence. -/
theorem summable_exp_excess_of_moving_terminal_defect {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)))
    (hD : ‖W‖ < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (H : ℕ → ℝ) (hH : Monotone H)
    (hw : Summable fun k : ℕ => (Real.exp (H (k-1))*Z 0 k)^2)
    (N : ℕ) (τ C : ℕ → ℝ)
    (hτ : ∀ n, VariableExposureHit H Z T (N+n) (τ n))
    (hC : ∀ n t, t ∈ Ico (τ n) T → (∫ u in τ n..t, negPart (Z u) (N+n)) ≤ C n) :
    Summable (fun n : ℕ => Real.exp (((N+n+1 : ℕ) : ℝ)*(-Real.log μ) - 2*C n)) := by
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2
  have hD0 : 0 < D := by
    dsimp [D]
    nlinarith [norm_nonneg W, norm_nonneg (terminalPhysicalScale μ hμ1.le (Z 0)),
      mul_pos (sub_pos.mpr hD) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg W) hD)
        (norm_nonneg W))]
  let A : L2 := ⟨fun j => Real.exp (H (j-1))*Z 0 j, (memℓp_two_iff _).mpr hw⟩
  have hs : Summable fun n : ℕ => frozenTailEnergy μ (N+n+1) A / D := by
    simpa only [Nat.add_right_comm] using
      ((frozenTailEnergy_sum_le hμ0.le hμ1 (N+1) A).1.mul_right D⁻¹)
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hs
  have hh := physical_defect_le_of_late_exposure_cap hμ0 hμ1.le hT hZ hW
    (hτ n).1 (N+n) (C n) (hC n)
  change D ≤ μ^(N+n+1)*frozenTailEnergy μ (N+n+1) (Z (τ n))*Real.exp (2*C n) at hh
  have hcap := cold_hit_tail_energy_le hμ0.le hμ1 hZ H hH hw (hτ n)
  change frozenTailEnergy μ (N+n+1) (Z (τ n)) ≤ frozenTailEnergy μ (N+n+1) A at hcap
  have he : μ^(N+n+1)*Real.exp (2*C n) =
      Real.exp (2*C n - (((N+n+1 : ℕ) : ℝ)*(-Real.log μ))) := by
    have hx : μ^(N+n+1) = Real.exp (((N+n+1 : ℕ) : ℝ)*Real.log μ) := by
      rw [Real.exp_nat_mul, Real.exp_log hμ0]
    rw [hx, ← Real.exp_add]
    congr 1
    ring
  have hb : D ≤ frozenTailEnergy μ (N+n+1) A *
      Real.exp (2*C n - (((N+n+1 : ℕ) : ℝ)*(-Real.log μ))) := calc
    _ ≤ _ := hh
    _ ≤ μ^(N+n+1)*frozenTailEnergy μ (N+n+1) A*Real.exp (2*C n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (pow_nonneg hμ0.le _))
        (Real.exp_nonneg _)
    _ = _ := by rw [← he]; ac_rfl
  apply (le_div_iff₀ hD0).2
  apply (le_of_mul_le_mul_right ?_ (Real.exp_pos (2*C n - (((N+n+1 : ℕ) : ℝ)*(-Real.log μ)))))
  calc
    _ = D := by
      rw [mul_right_comm, ← Real.exp_add, show (((N+n+1 : ℕ) : ℝ)*(-Real.log μ) - 2*C n) +
        (2*C n - (((N+n+1 : ℕ) : ℝ)*(-Real.log μ))) = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ _ := hb

end Obukhov
