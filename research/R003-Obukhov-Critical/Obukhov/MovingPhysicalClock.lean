import Obukhov.PhysicalExposureTime
import Obukhov.MovingTerminalDefect

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

/-- A polynomially bounded physical clock on a cofinal set of actual
first-hit windows precludes a terminal energy defect. The fourth-power
form avoids fractional exponents and includes the exact coefficient. -/
theorem no_defect_of_cofinal_moving_physical_clock {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)))
    (H : ℕ → ℝ) (hH : Monotone H)
    (hw : Summable fun k : ℕ => (Real.exp (H (k-1))*Z 0 k)^2)
    (N : ℕ) (hN : 3 ≤ N) (τ C : ℕ → ℝ)
    (hτ : ∀ n, VariableExposureHit H Z T (N+n) (τ n))
    (hC0 : ∀ n, 0 ≤ C n)
    (hclock : ∀ n, let r := Real.sqrt μ
      let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
      (T-τ n)^3*(M^3*(5+r)/r)*r^(N+n) ≤ (C n*r^(N+n))^4)
    (B : ℝ) (hB : ∃ᶠ n : ℕ in atTop,
      C n ≤ ((N+n+1 : ℕ) : ℝ)*(-Real.log μ)/2 + B) :
    ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ := by
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hle : ‖W‖ ≤ ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ :=
    lp.norm_le_of_tendsto
      ((eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)).mono (fun _ ht =>
        (terminalPhysicalScale_norm_conserved hμ0.le hμ1.le hZ ht).le))
      (tendsto_pi_nhds.2 hW)
  by_contra hne
  have hD := lt_of_le_of_ne hle hne
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Ico (τ n) T) :
     (∫ u in τ n..t, negPart (Z u) (N+n)) ≤ C n := by
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
    let R := r^(N+n)
    have hr : 0 < r := Real.sqrt_pos.mpr hμ0
    have hR : 0 < R := pow_pos hr _
    have heq : N+n-3+3 = N+n := by omega
    have hh := physical_exposure_time_fourth hμ0 hμ1.le hZ (hτ n).1.1 ht.1 ht.2 (N+n-3)
    dsimp only at hh
    rw [heq] at hh
    change ((∫ u in τ n..t, negPart (Z u) (N+n))*R)^4 ≤
      (t-τ n)^3*(M^3*(5+r)/r)*R at hh
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ht.1)
      (sub_le_sub_right ht.2.le (τ n)) 3
    have hcoef : 0 ≤ M^3*(5+r)/r := by
      have hM : 0 ≤ M := norm_nonneg _
      positivity
    have ht4 := hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow hcoef) hR.le).trans (hclock n))
    apply (le_of_mul_le_mul_right ?_ hR)
    exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg (hC0 n) hR.le) ht4
  have hs := summable_exp_excess_of_moving_terminal_defect hμ0 hμ1 hT hZ hW hD H hH hw N τ C hτ he
  have hpos : Real.exp (-2*B) ≤ 0 := by
    apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hs.tendsto_atTop_zero
    exact hB.mono fun n hn => Real.exp_le_exp.mpr (by linarith only [hn])
  exact (not_lt_of_ge hpos (Real.exp_pos _))

end Obukhov
