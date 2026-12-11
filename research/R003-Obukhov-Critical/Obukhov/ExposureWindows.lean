import Obukhov.ExposureContinuation

/-!
# First-hitting windows for cumulative negative-shell exposure

An exposure threshold of one at the next shell requires a logarithmic
amount of predecessor exposure over the window following the predecessor's
first threshold. The valid lower bound also contains its duration.
-/

open Set

noncomputable section

namespace Obukhov

private lemma window_neg_continuous {S : ℝ} {Z : ℝ → L2}
    (hZ : ContinuousOn Z (Icc 0 S)) (k : ℕ) :
    ContinuousOn (fun s => negPart (Z s) k) (Icc 0 S) := by
  unfold negPart
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hneg := ((coord k).continuous.comp_continuousOn hZ).neg
  exact hmax.comp_continuousOn (hneg.prodMk continuousOn_const)

private lemma preterminal_closed_window {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1, ht.2.trans_lt hS⟩).mono
    (fun _ hs => ⟨hs.1, hs.2.trans_lt hS⟩)

private lemma window_exposure_split {S a b : ℝ} {Z : ℝ → L2}
    (hZ : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a + (∫ s in a..b, negPart (Z s) k) = negExposure Z k b := by
  have hC := window_neg_continuous hZ k
  have h0a : IntervalIntegrable (fun s => negPart (Z s) k) MeasureTheory.volume 0 a :=
    (hC.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable
  have hab' : IntervalIntegrable (fun s => negPart (Z s) k) MeasureTheory.volume a b :=
    (hC.mono (by
      rw [uIcc_of_le hab]
      exact Icc_subset_Icc ha hb)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals h0a hab'

private lemma window_exposure_mono {S a b : ℝ} {Z : ℝ → L2}
    (hZ : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a ≤ negExposure Z k b := by
  have h := window_exposure_split hZ ha hab hb k
  have hp : (0 : ℝ) ≤ ∫ s in a..b, negPart (Z s) k :=
    intervalIntegral.integral_nonneg hab (fun s _ => le_max_right _ _)
  linarith

/-- The new exposure acquired by a shell during a window is at most the
window length times its initial negative part times the exponential of the
predecessor's final cumulative exposure. -/
theorem negExposure_window_growth {μ T a b : ℝ} (hμ : 0 ≤ μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) :
    negExposure Z (k+1) b - negExposure Z (k+1) a ≤
      (b-a) * negPart (Z 0) (k+1) * Real.exp (negExposure Z k b) := by
  have hb0 := ha.trans hab
  have hD := preterminal_closed_window hZ hb
  have hC : ContinuousOn Z (Icc 0 b) := fun s hs => (hD s hs).continuousWithinAt
  have hsplit := window_exposure_split hC ha hab le_rfl (k+1)
  have hcont := window_neg_continuous hC (k+1)
  have hI : IntervalIntegrable (fun s => negPart (Z s) (k+1)) MeasureTheory.volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha le_rfl)).intervalIntegrable
  let C := negPart (Z 0) (k+1) * Real.exp (negExposure Z k b)
  have hmon := intervalIntegral.integral_mono_on hab hI
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b : IntervalIntegrable
      (fun _ : ℝ => C) MeasureTheory.volume a b) (fun s hs => by
        have hs' : s ∈ Icc 0 b := ⟨ha.trans hs.1, hs.2⟩
        exact (negPart_le_exposure hμ hb0 hD k hs').trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (window_exposure_mono hC hs'.1 hs'.2 le_rfl k)) (le_max_right _ _)))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmon
  dsimp [C] at hmon
  nlinarith only [hsplit, hmon]

/-- Quantitative first-hitting window charge. The two endpoint equalities
are enough: no global assertion about the existence of hitting times is used.
The hypothesis on the initial tail ensures that logarithms have positive
arguments; positivity of the individual next-shell amplitude follows from
the endpoint equality. -/
theorem negExposure_log_window_charge {μ T τ σ : ℝ} (hμ : 0 ≤ μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hτ : 0 ≤ τ) (hτσ : τ < σ)
    (hσ : σ < T) (k : ℕ) (hfirst : negExposure Z k τ = 1)
    (hnext : negExposure Z (k+1) σ = 1)
    (hsmall : T * negPart (Z 0) (k+1) * Real.exp 1 < 1) :
    Real.log ((1 - T * negPart (Z 0) (k+1) * Real.exp 1) /
      ((σ-τ) * negPart (Z 0) (k+1))) - 1 ≤
      negExposure Z k σ - negExposure Z k τ := by
  have hpre := negExposure_recurrence hμ hτ (hτσ.trans hσ).le
    (preterminal_closed_window hZ (hτσ.trans hσ)) k
  rw [hfirst] at hpre
  have hΔ := negExposure_window_growth hμ hZ hτ hτσ.le hσ k
  rw [hnext] at hΔ
  have hpos : 0 < negPart (Z 0) (k+1) := by
    by_contra! hb
    have hz : negPart (Z 0) (k+1) = 0 := hb.antisymm (le_max_right _ _)
    rw [hz, mul_zero, zero_mul] at hpre hΔ
    linarith
  have hden : 0 < (σ-τ) * negPart (Z 0) (k+1) := mul_pos (sub_pos.mpr hτσ) hpos
  have hnum : 0 < 1 - T * negPart (Z 0) (k+1) * Real.exp 1 := sub_pos.mpr hsmall
  have he : (1 - T * negPart (Z 0) (k+1) * Real.exp 1) /
      ((σ-τ) * negPart (Z 0) (k+1)) ≤ Real.exp (negExposure Z k σ) := by
    apply (div_le_iff₀ hden).mpr
    rw [mul_comm (Real.exp (negExposure Z k σ))]
    linarith
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show (1 - T * negPart (Z 0) (k+1) * Real.exp 1) /
      ((σ-τ) * negPart (Z 0) (k+1)) ∈ Ioi (0:ℝ) from div_pos hnum hden)
    (show Real.exp (negExposure Z k σ) ∈ Ioi (0:ℝ) from Real.exp_pos _)
    he
  rw [Real.log_exp] at hlog
  rw [hfirst]
  linarith

end Obukhov

