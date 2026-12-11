import Obukhov.LinearLogClockData
import Obukhov.TerminalLinearClock

/-! A full log-factor obstruction, using the duration of each first-hit
window rather than only the total horizon. -/

open Filter Set
open scoped Topology

noncomputable section

namespace Obukhov

/-- A logarithmic upper-envelope coefficient on a putative singular
solution is at least 1/(-log(sqrt μ)), not merely positive. -/
theorem one_le_linearLog_coefficient_of_unbounded {μ T c B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hc : 0 ≤ c)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k : ℕ, (T-t)*negPart (Z t) k ≤
      c*(-Real.log (T-t))+B) :
    1 ≤ c * (-Real.log (Real.sqrt μ)) := by
  obtain ⟨L,hL,_,D,hupper,hM,hstep⟩ :=
    linearLog_clock_data_of_unbounded hμ hμ1 hT hc hZ hunbd hbound
  have hQ0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hQ1 : Real.sqrt μ < 1 := by simpa using Real.sqrt_lt_sqrt hμ.le hμ1
  exact one_le_mul_of_eventual_linear_clock (neg_pos.mpr (Real.log_neg hQ0 hQ1)) hc hL
    (Eventually.of_forall hupper) (Eventually.of_forall fun n => ⟨hM n,hstep n⟩)

/-- Even a near-terminal logarithmic bound of coefficient c below the
threshold, with arbitrary additive constant, must fail arbitrarily late. -/
theorem exists_linearLog_negPart_violation {μ T s c B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    (hc : 0 ≤ c) (hsmall : c*(-Real.log (Real.sqrt μ)) < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ t ∈ Ico s T, ∃ k : ℕ, c*(-Real.log (T-t))+B < (T-t)*negPart (Z t) k := by
  by_contra! hbound
  have hT := hs.1.trans_lt hs.2
  have hZc : ContinuousOn Z (Icc 0 s) := by
    intro t ht
    exact ((hZ t ⟨ht.1,ht.2.trans_lt hs.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hs.2⟩)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  let B' := max B (T*M + c*Real.log T)
  have hglob : ∀ t ∈ Ico 0 T, ∀ k : ℕ,
      (T-t)*negPart (Z t) k ≤ c*(-Real.log (T-t))+B' := by
    intro t ht k
    by_cases ht' : s ≤ t
    · exact (hbound t ⟨ht',ht.2⟩ k).trans (add_le_add_left (le_max_left _ _) _)
    have hs' : t ≤ s := (not_le.mp ht').le
    have hpart : negPart (Z t) k ≤ M :=
      (max_le ((neg_le_abs _).trans (abs_apply_le (Z t) k)) (norm_nonneg _)).trans
        (hM t ⟨ht.1,hs'⟩)
    have hR : T-t ≤ T := by linarith [ht.1]
    have hprod := mul_le_mul hR hpart
      (show 0 ≤ negPart (Z t) k from le_max_right _ _) hT.le
    have hlog := Real.log_le_log (sub_pos.mpr ht.2) hR
    have hh := mul_le_mul_of_nonneg_left hlog hc
    have hB' : T*M+c*Real.log T ≤ B' := le_max_right _ _
    linarith only [hprod,hh,hB']
  exact (not_le_of_gt hsmall) (one_le_linearLog_coefficient_of_unbounded
    hμ hμ1 hT hc hZ hunbd hglob)

end Obukhov
