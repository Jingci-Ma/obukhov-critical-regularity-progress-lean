import Obukhov.WeightedMoment
import Obukhov.WeightedExposureBridge

/-! A sign-independent strengthening of the weighted log blow-up obstruction. -/

open Set

noncomputable section

namespace Obukhov

/-- A putative finite-time blow-up satisfies the weighted-log condition for
every subendpoint weight q (q³ < μ), with no sign-flip assumptions. Here q is
the square root of the base of the spacetime energy weight. -/
theorem moment_weight_log_summable_of_unbounded {μ q T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    (hq0 : 0 < q) (hq1 : q < 1) (hd : q^3 < μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    Summable (fun k : ℕ => q^k * Real.log (1/(T * negPart (Z 0) (k+1)))) := by
  obtain ⟨C, _, hC⟩ := momentEnergy_spacetime_bound hμ hμ1 hq0 hq1 hd hZ
  refine weighted_log_summable_of_spacetime hμ hμ1 hT hq0 hq1 hZ
    (P := fun t => momentEnergy q (Z t)) (B := C)
    ?_ (fun t _ => momentEnergy_nonneg (Z t)) ?_ hC hunbd
  · intro S hS
    apply (momentEnergy_continuous hq0.le hq1.le).comp_continuousOn
    intro t ht
    exact ((hZ t ⟨ht.1, ht.2.trans_lt hS.2⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt hS.2⟩)).continuousWithinAt
  · intro t _ k
    have hn : negPart (Z t) k ≤ |Z t k| := max_le (neg_le_abs _) (abs_nonneg _)
    have hp := mul_le_mul_of_nonneg_left hn (pow_nonneg hq0.le k)
    have he := momentEnergy_coord_le hq0.le hq1.le (Z t) k
    have hv : q^k * |Z t k| = |momentV q (Z t) k| := by
      rw [momentV, abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)]
    rw [hv] at hp
    have hsq : |momentV q (Z t) k|^2 ≤ momentEnergy q (Z t) := by
      rw [sq_abs]
      exact he
    nlinarith [sq_nonneg (|momentV q (Z t) k| - 1/2)]

/-- Divergence at a single admissible subendpoint weight excludes a finite
terminal time of a critical solution. -/
theorem extend_of_moment_weight_log_nonsummable {μ q T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    (hq0 : 0 < q) (hq1 : q < 1) (hd : q^3 < μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hnonsummable : ¬ Summable (fun k : ℕ => q^k * Real.log (1/(T * negPart (Z 0) (k+1))))) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F μ (W t)) (Icc 0 S) t := by
  have hb : ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M := by
    by_contra h
    exact hnonsummable (moment_weight_log_summable_of_unbounded hμ hμ1 hT hq0 hq1 hd hZ h)
  obtain ⟨M, hM⟩ := hb
  exact extend_of_preterminal_norm_bound hμ.le hμ1 hT hZ hM

end Obukhov
