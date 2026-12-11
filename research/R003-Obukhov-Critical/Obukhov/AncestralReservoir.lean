import Obukhov.NormalizedTailMaxima
import Obukhov.TerminalLateExposure

open Set MeasureTheory

noncomputable section
namespace Obukhov

private theorem reservoir_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) (z : L2) :
    0 ≤ frozenTailEnergy μ j z := tsum_nonneg fun _ => by positivity

private theorem reservoir_coord_le {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) (z : L2) :
    (z j)^2 ≤ frozenTailEnergy μ j z := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  have h : Summable (fun n : ℕ => μ^n*(z (j+n))^2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ hμ1) (sq_nonneg _)).trans_eq
        (one_mul _)) hs
  simpa using h.le_tsum 0 (fun _ _ => by positivity)

private theorem ancestral_older_nonpos {μ T a u : ℝ}
    (hμ : 0 ≤ μ) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hu : u < T) (k : ℕ) (hneg : Z u (k+2) ≤ 0)
    (t : ℝ) (ht : t ∈ Icc a u) : Z t (k+2) ≤ 0 := by
  apply le_of_not_gt
  intro hp
  have hD (s : ℝ) (hs : s ∈ Icc t u) :
      HasDerivWithinAt Z (F μ (Z s)) (Icc t u) s :=
    (hZ s ⟨ha.trans (ht.1.trans hs.1), hs.2.trans_lt hu⟩).mono
      (fun _ hy => ⟨ha.trans (ht.1.trans hy.1), hy.2.trans_lt hu⟩)
  have hh := ahead_le hμ ht.2 hD k
  exact (not_lt_of_ge (neg_nonneg.mpr hneg))
    (hh.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (Real.exp_pos _)))

/-- Under the upstream terminal sign condition, the intermediate
normalized physical suffix cannot decrease before the observed peak. -/
theorem ancestral_reservoir_mono {μ T a u : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hu : u < T) (k : ℕ) (hneg : Z u (k+2) ≤ 0) :
    MonotoneOn (fun t => frozenTailEnergy μ (k+3) (Z t)) (Icc a u) := by
  have hD (t : ℝ) (ht : t ∈ Icc a u) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc a u) t :=
    (hZ t ⟨ha.trans ht.1, ht.2.trans_lt hu⟩).mono
      (fun _ hy => ⟨ha.trans hy.1, hy.2.trans_lt hu⟩)
  have hc : ContinuousOn Z (Icc a u) := fun t ht => (hD t ht).continuousWithinAt
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a u)
    (f' := fun t => -2*(Z t (k+2)*(Z t (k+3))^2))
  · simp only [normalizedTail_eq_inner hμ hμ1]
    exact ((wmul (tailWt μ (k+3)) (abs_tailWt_le hμ hμ1 (k+3))).continuous.comp_continuousOn hc).inner hc
  · intro t ht
    rw [interior_Icc] at ht ⊢
    exact (frozenTailEnergy_hasDerivAt hμ hμ1 hZ
      ⟨ha.trans_lt ht.1, ht.2.trans hu⟩ (k+2)).hasDerivWithinAt
  · intro t ht
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg
        (ancestral_older_nonpos hμ hZ ha hu k hneg t (interior_subset ht)) (sq_nonneg _))

/-- The nearest older reservoir caps the exponential growth of a downstream
tail if its own predecessor is still nonpositive at the observation time. -/
theorem ancestral_reservoir_bound {μ T a u : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u < T) (k : ℕ)
    (hneg : Z u (k+2) ≤ 0) :
    frozenTailEnergy μ (k+4) (Z u) ≤
      frozenTailEnergy μ (k+4) (Z a) *
        Real.exp (2*(u-a)*Real.sqrt (frozenTailEnergy μ (k+3) (Z u))) := by
  let C := Real.sqrt (frozenTailEnergy μ (k+3) (Z u))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hD (t : ℝ) (ht : t ∈ Icc a u) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc a u) t :=
    (hZ t ⟨ha.trans ht.1, ht.2.trans_lt hu⟩).mono
      (fun _ hy => ⟨ha.trans hy.1, hy.2.trans_lt hu⟩)
  have hc : ContinuousOn Z (Icc a u) := fun t ht => (hD t ht).continuousWithinAt
  have hcc : ContinuousOn (fun t => Z t (k+3)) (Icc a u) :=
    (coord (k+3)).continuous.comp_continuousOn hc
  have hnc : ContinuousOn (fun t => negPart (Z t) (k+3)) (Icc a u) :=
    (continuous_fst.max continuous_snd).comp_continuousOn
      (hcc.neg.prodMk continuousOn_const)
  have hI : (∫ t in a..u, negPart (Z t) (k+3)) ≤ (u-a)*C := by
    calc
      _ ≤ ∫ _ in a..u, C := by
        refine intervalIntegral.integral_mono_on hau (hnc.intervalIntegrable_of_Icc hau)
          (continuous_const.intervalIntegrable _ _) ?_
        intro t ht
        have hmono := ancestral_reservoir_mono hμ hμ1 hZ ha hu k hneg ht
          ⟨hau, le_rfl⟩ ht.2
        have hsq := (reservoir_coord_le hμ hμ1 (k+3) (Z t)).trans hmono
        have hsC : C^2 = frozenTailEnergy μ (k+3) (Z u) :=
          Real.sq_sqrt (reservoir_nonneg hμ (k+3) (Z u))
        have hA : |Z t (k+3)| ≤ C := by
          apply le_of_not_gt
          intro hbad
          have := mul_pos (sub_pos.2 hbad)
            (show 0 < |Z t (k+3)| + C by linarith)
          nlinarith [sq_abs (Z t (k+3))]
        exact max_le ((neg_le_abs _).trans hA) hC
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  exact (frozenTailEnergy_le_late_exposure hμ hμ1 hZ ha hau hu (k+3)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (reservoir_nonneg hμ (k+4) (Z a)))

/-- A positive downstream target requires logarithmic older-reservoir
amplitude times elapsed time. Positivity of the seed follows, not assumed. -/
theorem ancestral_reservoir_log {μ T a u m : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u < T) (k : ℕ)
    (hneg : Z u (k+2) ≤ 0) (hm : 0 < m)
    (htarget : m ≤ frozenTailEnergy μ (k+4) (Z u)) :
    Real.log m - Real.log (frozenTailEnergy μ (k+4) (Z a)) ≤
      2*(u-a)*Real.sqrt (frozenTailEnergy μ (k+3) (Z u)) := by
  have h := htarget.trans (ancestral_reservoir_bound hμ hμ1 hZ ha hau hu k hneg)
  have hp := hm.trans_le h
  have hs := pos_of_mul_pos_left hp (Real.exp_nonneg _)
  have hlog := Real.log_le_log hm h
  rw [Real.log_mul hs.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  linarith

end Obukhov
