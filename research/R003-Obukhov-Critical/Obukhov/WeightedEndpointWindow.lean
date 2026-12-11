import Obukhov.WeightedMomentEndpoint

/-! At the first-hit threshold, the successor shell's exposure is capped.
This removes the square-root loss of the general endpoint pointwise estimate. -/

open Set

noncomputable section
namespace Obukhov

private lemma momentV_sq_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : L2) :
    Summable fun k : ℕ => (momentV q z k)^2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (summable_sq z)
  have hh : (q ^ k)^2 ≤ 1 := pow_le_one₀ (pow_nonneg hq0 k) (pow_le_one₀ hq0 hq1)
  rw [momentV, mul_pow]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (z k))).trans_eq (one_mul _)

private lemma endpoint_diff_sq_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (z : L2) :
    Summable fun k : ℕ => (momentV q z (k+1) - momentV q z k)^2 := by
  have hV := momentV_sq_summable hq0.le hq1.le z
  have hV' := (summable_nat_add_iff 1).2 hV
  exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => by
    nlinarith [sq_nonneg (momentV q z (k+1) + momentV q z k)])
    ((hV'.add hV).mul_left 2)

private lemma endpointBudget_diff_sq_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : L2) (k : ℕ) :
    (momentV q z (k+1)-momentV q z k)^2 ≤ endpointBudget q hq0 hq1 z := by
  rw [endpointBudget_eq_gradient hq0 hq1]
  exact ((endpoint_diff_sq_summable hq0 hq1 z).le_tsum k (fun _ _ => sq_nonneg _)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

private lemma endpoint_negPart_shift_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : L2) (k : ℕ) :
    q^k * negPart z k ≤ 1 + endpointBudget q hq0 hq1 z + q^(k+1) * negPart z (k+1) := by
  let a := momentV q z k
  let b := momentV q z (k+1)
  have hneg (j : ℕ) : q^j * negPart z j = max (-momentV q z j) 0 := by
    unfold negPart momentV
    rw [mul_max_of_nonneg _ _ (pow_nonneg hq0.le _), mul_neg, mul_zero]
  have hM : max (-a) 0 ≤ |b-a| + max (-b) 0 := by
    apply max_le
    · linarith [le_abs_self (b-a), le_max_left (-b) 0]
    · positivity
  have hab : |b-a| ≤ 1+(b-a)^2 := by
    nlinarith [sq_nonneg (|b-a|-1), sq_abs (b-a)]
  have hsq := endpointBudget_diff_sq_le hq0 hq1 z k
  change (b-a)^2 ≤ endpointBudget q hq0 hq1 z at hsq
  rw [hneg k, hneg (k+1)]
  change max (-a) 0 ≤ _
  linarith only [hM, hab, hsq]

/-- A first-hit window pays its predecessor exposure via the endpoint gradient.
The successor's weighted exposure costs at most the geometric surcharge q^(k+1). -/
theorem endpoint_window_charge_le {q T u v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution (q^3) T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ)
    (hCap : negExposure Z (k+1) v ≤ 1) :
    q^k * (negExposure Z k v - negExposure Z k u) ≤
      v-u + (∫ s in u..v, endpointBudget q hq0 hq1 (Z s)) + q^(k+1) := by
  have hc : ContinuousOn Z (Icc 0 v) := fun s hs =>
    ((hZ s ⟨hs.1, hs.2.trans_lt hv⟩).mono
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hv⟩)).continuousWithinAt
  have hn (j : ℕ) : ContinuousOn (fun s => negPart (Z s) j) (Icc 0 v) := by
    unfold negPart
    have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    have hneg := ((coord j).continuous.comp_continuousOn hc).neg
    exact hmax.comp_continuousOn (hneg.prodMk continuousOn_const)
  have h0u (j : ℕ) : IntervalIntegrable (fun s => negPart (Z s) j) MeasureTheory.volume 0 u :=
    ((hn j).mono (Icc_subset_Icc_right huv)).intervalIntegrable_of_Icc hu
  have huv' (j : ℕ) : IntervalIntegrable (fun s => negPart (Z s) j) MeasureTheory.volume u v :=
    ((hn j).mono (Icc_subset_Icc hu le_rfl)).intervalIntegrable_of_Icc huv
  have hP : IntervalIntegrable (fun s => endpointBudget q hq0 hq1 (Z s))
      MeasureTheory.volume u v :=
    (((endpointBudget_continuous hq0 hq1).comp_continuousOn hc).mono
      (Icc_subset_Icc hu le_rfl)).intervalIntegrable_of_Icc huv
  have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume u v :=
    continuous_const.intervalIntegrable _ _
  have hNext := (huv' (k+1)).const_mul (q^(k+1))
  have hmono := intervalIntegral.integral_mono_on huv ((huv' k).const_mul (q^k))
    ((hOne.add hP).add hNext) (fun s _ => endpoint_negPart_shift_le hq0 hq1 (Z s) k)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hOne.add hP) hNext,
    intervalIntegral.integral_add hOne hP, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul] at hmono
  have hsplit (j : ℕ) : (∫ s in u..v, negPart (Z s) j) =
      negExposure Z j v - negExposure Z j u := by
    have h := intervalIntegral.integral_add_adjacent_intervals (h0u j) (huv' j)
    unfold negExposure
    linarith only [h]
  rw [hsplit k, hsplit (k+1)] at hmono
  have h0 : 0 ≤ negExposure Z (k+1) u :=
    intervalIntegral.integral_nonneg hu (fun _ _ => le_max_right _ _)
  have he := mul_le_mul_of_nonneg_left
    (show negExposure Z (k+1) v - negExposure Z (k+1) u ≤ 1 by linarith) (pow_nonneg hq0.le (k+1))
  nlinarith only [hmono, he]

end Obukhov
