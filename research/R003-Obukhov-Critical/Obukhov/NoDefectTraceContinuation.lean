import Obukhov.NoPhysicalDefect

open Filter Set
open scoped Real Topology
noncomputable section
namespace Obukhov

/-- Strong physical convergence at every finite endpoint of a critical
trajectory. It does not imply strong convergence of the critical norm. -/
theorem exists_strong_physical_terminal_trace {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) :
    ∃ W : L2, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t))
      (𝓝[Ico 0 T] T) (𝓝 W) ∧ ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ := by
  obtain ⟨W,_,hW⟩ := exists_terminal_physical_trace hμ hμ1.le hT hZ
  have he := no_physical_terminal_defect hμ hμ1 hT hZ hW
  exact ⟨W,(terminal_physical_tendsto_iff_no_defect hμ.le hμ1.le hT hZ hW).2 he,he⟩

/-- In the critical problem bounded terminal shell values suffice for
continuation without any independent energy or sign hypothesis. -/
theorem extend_of_bounded_terminal_trace {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (v : ℕ → ℝ)
    (hBound : ∃ M : ℝ, ∀ k, |v k| ≤ M)
    (hCoord : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (v k))) :
    ∃ S > T, ∃ U : ℝ → L2, EqOn U Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t := by
  obtain ⟨W,hv,_⟩ := terminal_physical_trace_of_coordinates hμ.le hμ1.le hT hZ hCoord
  have hW (j : ℕ) : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)) := by
    simpa only [terminalPhysicalScale_apply,hv j] using (hCoord j).const_mul ((Real.sqrt μ)^j)
  have he := no_physical_terminal_defect hμ hμ1 hT hZ hW
  apply extend_of_bounded_terminal_trace_no_defect hμ hμ1.le hT hZ v hBound hCoord
  rw [physicalSq_eq_tsum, ← terminalPhysicalScale_sq hμ.le hμ1.le, ← he, norm_sq_eq_tsum]
  congr 1
  funext k
  rw [hv k, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hμ.le]

end Obukhov
