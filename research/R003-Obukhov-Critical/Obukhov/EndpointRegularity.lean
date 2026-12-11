import Obukhov.WeightedMomentEndpoint
import Obukhov.WeightedEndpointWindow
import Obukhov.WeightedExposureBridge

/-! Endpoint version of the signed-moment exposure obstruction. -/

open Set

noncomputable section

namespace Obukhov

/-- The extra denominator at the critical geometric weight is the discrete
gradient cost of reaching shell k from shell zero. -/
def endpointExposureWeight (q : ℝ) (k : ℕ) : ℝ := q^k / Real.sqrt ((k : ℝ)+1)

private lemma endpointExposureWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (k : ℕ) :
    0 ≤ endpointExposureWeight q k := by
  unfold endpointExposureWeight
  positivity

private lemma endpointExposureWeight_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (endpointExposureWeight q) := by
  apply Summable.of_nonneg_of_le (endpointExposureWeight_nonneg hq0) _
    (summable_geometric_of_lt_one hq0 hq1)
  intro k
  have hd : (1 : ℝ) ≤ Real.sqrt ((k : ℝ)+1) := by
    calc
      (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg k))
  exact div_le_self (pow_nonneg hq0 k) hd

/-- Blow-up imposes a log-summability condition even at q³ = μ, with the
discrete-gradient denominator. -/
theorem endpoint_weight_log_summable_of_unbounded {q T : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution (q^3) T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    Summable (fun k : ℕ => endpointExposureWeight q k *
      Real.log (1/(T * negPart (Z 0) (k+1)))) := by
  obtain ⟨C, _, hC⟩ := endpointBudget_spacetime_bound hq0 hq1 hZ
  refine weighted_log_summable_of_summable_weights
    (pow_pos hq0 _) (pow_le_one₀ hq0.le hq1.le) hT
    (endpointExposureWeight q) (endpointExposureWeight_nonneg hq0.le)
    (endpointExposureWeight_summable hq0.le hq1) hZ
    (P := fun t => endpointBudget q hq0 hq1 (Z t)) (B := C)
    ?_ (fun t _ => endpointBudget_nonneg hq0 hq1 (Z t)) ?_ hC hunbd
  · intro S hS
    apply (endpointBudget_continuous hq0 hq1).comp_continuousOn
    intro t ht
    exact ((hZ t ⟨ht.1, ht.2.trans_lt hS.2⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt hS.2⟩)).continuousWithinAt
  · intro t _ k
    have hn : negPart (Z t) k ≤ |Z t k| := max_le (neg_le_abs _) (abs_nonneg _)
    have hp := mul_le_mul_of_nonneg_left hn (endpointExposureWeight_nonneg hq0.le k)
    have he := endpointBudget_coord_le hq0 hq1 (Z t) k
    have hs : (endpointExposureWeight q k * |Z t k|)^2 ≤ endpointBudget q hq0 hq1 (Z t) := by
      unfold endpointExposureWeight
      rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1),
        mul_pow, sq_abs]
      simpa only [momentV, mul_pow] using he
    nlinarith [sq_nonneg (endpointExposureWeight q k * |Z t k| - 1/2)]

/-- Divergence of the endpoint weighted-log series enforces proper continuation. -/
theorem extend_of_endpoint_weight_log_nonsummable {q T : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution (q^3) T Z)
    (hnonsummable : ¬ Summable (fun k : ℕ => endpointExposureWeight q k *
      Real.log (1/(T * negPart (Z 0) (k+1))))) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F (q^3) (W t)) (Icc 0 S) t := by
  have hb : ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M := by
    by_contra h
    exact hnonsummable (endpoint_weight_log_summable_of_unbounded hq0 hq1 hT hZ h)
  obtain ⟨M, hM⟩ := hb
  exact extend_of_preterminal_norm_bound (pow_nonneg hq0.le _) (pow_le_one₀ hq0.le hq1.le) hT hZ hM

/-- A successor's first exposure hit bounds its exposure throughout the
preceding window. Together with the endpoint gradient estimate this removes
the pointwise square-root shell-index loss from the log-summability condition. -/
theorem endpoint_geometric_log_summable_of_unbounded {q T : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution (q^3) T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    Summable (fun k : ℕ => q^k * Real.log (1/(T * negPart (Z 0) (k+1)))) := by
  obtain ⟨C, _, hC⟩ := endpointBudget_spacetime_bound hq0 hq1 hZ
  have hgeo := summable_geometric_of_lt_one hq0.le hq1
  have hshift := (summable_nat_add_iff 1).2 hgeo
  refine weighted_log_summable_of_window_budget
    (pow_pos hq0 _) (pow_le_one₀ hq0.le hq1.le) hT
    (fun k : ℕ => q^k) (fun k => pow_nonneg hq0.le k) hgeo
    (fun k : ℕ => q^(k+1)) hshift (fun k => pow_nonneg hq0.le (k+1)) hZ
    (P := fun t => endpointBudget q hq0 hq1 (Z t)) (B := C)
    ?_ (fun t _ => endpointBudget_nonneg hq0 hq1 (Z t)) ?_ hC hunbd
  · intro S hS
    apply (endpointBudget_continuous hq0 hq1).comp_continuousOn
    intro t ht
    exact ((hZ t ⟨ht.1, ht.2.trans_lt hS.2⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt hS.2⟩)).continuousWithinAt
  · intro u v hu huv hv k hnext
    exact endpoint_window_charge_le hq0 hq1 hZ hu huv hv k hnext.le

/-- Divergence with the full geometric endpoint weight excludes a finite
terminal time of a critical solution. -/
theorem extend_of_endpoint_geometric_log_nonsummable {q T : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution (q^3) T Z)
    (hnonsummable : ¬ Summable (fun k : ℕ => q^k * Real.log (1/(T * negPart (Z 0) (k+1))))) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F (q^3) (W t)) (Icc 0 S) t := by
  have hb : ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M := by
    by_contra h
    exact hnonsummable (endpoint_geometric_log_summable_of_unbounded hq0 hq1 hT hZ h)
  obtain ⟨M, hM⟩ := hb
  exact extend_of_preterminal_norm_bound (pow_nonneg hq0.le _) (pow_le_one₀ hq0.le hq1.le) hT hZ hM

end Obukhov
