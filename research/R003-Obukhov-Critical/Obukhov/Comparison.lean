import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A linear differential inequality (integrating factor)

If `y' ≤ b(t) y` on `[0,T]` with `b` continuous, then `y(t) ≤ y(0) exp(∫₀ᵗ b)`.
No sign assumption on `y` is needed; in particular `y(0) ≤ 0` forces `y ≤ 0`.
-/

open Set

namespace Obukhov

theorem le_mul_exp_integral {y b y' : ℝ → ℝ} {T : ℝ} (hb : Continuous b)
    (hy : ContinuousOn y (Icc 0 T))
    (hy' : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ico 0 T, y' t ≤ b t * y t) :
    ∀ t ∈ Icc 0 T, y t ≤ y 0 * Real.exp (∫ s in (0 : ℝ)..t, b s) := by
  set B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, b s with hBdef
  have hB : ∀ t, HasDerivAt B (b t) t := fun t =>
    (hb.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hBc : Continuous B := continuous_iff_continuousAt.2 fun t => (hB t).continuousAt
  have hE : ∀ t, HasDerivAt (fun t => Real.exp (-B t)) (Real.exp (-B t) * (-b t)) t :=
    fun t => (hB t).neg.exp
  set g : ℝ → ℝ := fun t => y t * Real.exp (-B t) with hg
  have hgc : ContinuousOn g (Icc 0 T) :=
    hy.mul (Real.continuous_exp.comp (continuous_neg.comp hBc)).continuousOn
  have hg' : ∀ t ∈ Ico 0 T, HasDerivWithinAt g
      (y' t * Real.exp (-B t) + y t * (Real.exp (-B t) * (-b t))) (Ici t) t :=
    fun t ht => (hy' t ht).mul (hE t).hasDerivWithinAt
  have key := image_le_of_deriv_right_le_deriv_boundary (f := g) (a := 0) (b := T) hgc hg'
    (B := fun _ => g 0) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have h1 := hle t ht
      have h2 := Real.exp_pos (-B t)
      have : y' t * Real.exp (-B t) + y t * (Real.exp (-B t) * (-b t))
          = Real.exp (-B t) * (y' t - b t * y t) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith))
  intro t ht
  have hgt := key ht
  have hB0 : B 0 = 0 := by simp [hBdef]
  simp only [hg, hB0, neg_zero, Real.exp_zero, mul_one] at hgt
  have hpos := Real.exp_pos (B t)
  have : y t = y t * Real.exp (-B t) * Real.exp (B t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hgt hpos.le

/-- Constant coefficient version. -/
theorem le_mul_exp {y y' : ℝ → ℝ} {T c : ℝ}
    (hy : ContinuousOn y (Icc 0 T))
    (hy' : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ico 0 T, y' t ≤ c * y t) :
    ∀ t ∈ Icc 0 T, y t ≤ y 0 * Real.exp (c * t) := by
  intro t ht
  have h := le_mul_exp_integral (b := fun _ => c) continuous_const hy hy' hle t ht
  simpa [intervalIntegral.integral_const, mul_comm] using h

lemma integral_le_mul {b : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t) (hb : Continuous b)
    (h : ∀ s ∈ Icc 0 t, b s ≤ C) : ∫ s in (0 : ℝ)..t, b s ≤ C * t := by
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
    (hb.intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t) h
  simpa [intervalIntegral.integral_const, mul_comm] using this

end Obukhov
