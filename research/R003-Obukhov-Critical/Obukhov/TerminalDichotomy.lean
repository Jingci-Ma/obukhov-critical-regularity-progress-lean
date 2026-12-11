import Obukhov.MovingTerminalDefect
import Obukhov.BoundedTerminalContinuation

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

/-- If the proper solution cannot continue and its coordinate trace is
bounded, physical energy must escape to arbitrarily high shells. -/
theorem terminal_defect_of_bounded_trace_of_no_extension {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ S > T, ∃ U : ℝ → L2, EqOn U Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t)
    (v : ℕ → ℝ) (hBound : ∃ M : ℝ, ∀ k, |v k| ≤ M)
    (hCoord : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (v k))) :
    ∃ W : L2, ‖W‖ < ‖terminalPhysicalScale μ hμ1 (Z 0)‖ ∧
      ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
        (𝓝[Ico 0 T] T) (𝓝 (W k)) := by
  obtain ⟨W,hW,hWle⟩ := terminal_physical_trace_of_coordinates hμ0.le hμ1 hT hZ hCoord
  refine ⟨W, lt_of_le_of_ne hWle ?_, fun k => ?_⟩
  · intro he
    apply hNo
    apply extend_of_bounded_terminal_trace_no_defect hμ0 hμ1 hT hZ v hBound hCoord
    have hs : (∑' k : ℕ, μ^k*(v k)^2) = ‖W‖^2 := by
      rw [norm_sq_eq_tsum]
      congr 1
      funext k
      rw [hW k, mul_pow, ←pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hμ0.le]
    exact hs.trans (by rw [he, terminalPhysicalScale_sq hμ0.le hμ1,
      physicalSq_eq_tsum hμ0.le hμ1])
  · simpa only [terminalPhysicalScale_apply,hW k] using
      (hCoord k).const_mul ((Real.sqrt μ)^k)

/-- An all-sign sufficient condition: a bounded coordinate trace and a
cofinal critical linear late-exposure cap imply continuation. -/
theorem extend_of_bounded_trace_and_cofinal_late_exposure {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (v : ℕ → ℝ) (hBound : ∃ M : ℝ, ∀ k, |v k| ≤ M)
    (hCoord : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (v k)))
    {s : ℝ} (hs : s ∈ Ico 0 T) (B : ℝ)
    (hC : ∃ᶠ m : ℕ in atTop, ∀ t ∈ Ico s T,
      (∫ u in s..t, negPart (Z u) m) ≤ ((m+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B) :
    ∃ S > T, ∃ U : ℝ → L2, EqOn U Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t := by
  by_contra hNo
  obtain ⟨W,hW,hCoordW⟩ :=
    terminal_defect_of_bounded_trace_of_no_extension hμ0 hμ1 hT hZ hNo v hBound hCoord
  exact hW.ne (terminal_no_defect_of_cofinal_critical_late_exposure hμ0 hμ1 hT hZ hCoordW hs B hC)

end Obukhov
