import Obukhov.PhysicalSuffixOccupation
import Obukhov.TerminalDefectFlux
import Obukhov.TypeIExclusion

open Set Filter MeasureTheory
open scoped Real Topology BigOperators
noncomputable section
namespace Obukhov

def defectTail (μ : ℝ) (Z : ℝ → L2) (t : ℝ) (j : ℕ) : ℝ :=
  μ^j*frozenTailEnergy μ j (Z t)

def defectShell (μ : ℝ) (Z : ℝ → L2) (t : ℝ) (j : ℕ) : ℝ :=
  -(Real.sqrt μ)^j * Z t j

theorem defectShell_sq_summable (hμ1 : μ ≤ 1)
    (Z : ℝ → L2) (t : ℝ) (j : ℕ) :
    Summable (fun n => (defectShell μ Z t (j+n))^2) := by
  simp only [defectShell,neg_mul,neg_sq, ← terminalPhysicalScale_apply hμ1]
  simpa only [Nat.add_comm j] using
    (summable_nat_add_iff j).2 (summable_sq (terminalPhysicalScale μ hμ1 (Z t)))

theorem defectTail_eq_tsum (hμ : 0 ≤ μ) (Z : ℝ → L2) (t : ℝ) (j : ℕ) :
    defectTail μ Z t j = ∑' n, (defectShell μ Z t (j+n))^2 := by
  unfold defectTail frozenTailEnergy
  rw [← tsum_mul_left]
  congr 1
  funext n
  simp only [defectShell, neg_mul, neg_sq, mul_pow]
  rw [← pow_mul, Nat.mul_comm (j+n) 2, pow_mul, Real.sq_sqrt hμ, pow_add]
  ring

theorem defectShell_sq_le_tail (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (Z : ℝ → L2) (t : ℝ) (j : ℕ) :
    (defectShell μ Z t j)^2 ≤ defectTail μ Z t j := by
  rw [defectTail_eq_tsum hμ]
  simpa using (defectShell_sq_summable hμ1 Z t j).le_tsum 0 (fun _ _ => sq_nonneg _)

set_option maxHeartbeats 3500000 in
/-- If every included shell is bounded in integral square and the
physical tail is nondecreasing, summation gives the tail at the left
endpoint. No interchange of an unbounded sum and integral is needed. -/
theorem scalar_bound_of_integrated_shells {μ T u v Q lower : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (j : ℕ)
    (hmon : ∀ t ∈ Icc u v, lower ≤ defectTail μ Z t j)
    (hQ : 0 ≤ Q)
    (hI : ∀ k ≥ j, (∫ t in u..v, (defectShell μ Z t k)^2) ≤ Q*μ^k) :
    (v-u)*lower ≤ (1-μ)⁻¹*(Q*μ^j) := by
  let p := fun (n : ℕ) (t : ℝ) => (defectShell μ Z t (j+n))^2
  let F := fun (n : ℕ) (t : ℝ) => ∑ l ∈ Finset.range n, p l t
  let B := fun t => defectTail μ Z t j
  let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  have hp (t : ℝ) : Summable (fun n => p n t) := defectShell_sq_summable hμ1.le Z t j
  have hB (t : ℝ) : B t = ∑' n, p n t := defectTail_eq_tsum hμ Z t j
  have hZc : ContinuousOn Z (Icc u v) := fun t ht =>
    ((hZ t ⟨hu.trans ht.1, ht.2.trans_lt hv⟩).mono
      (show Icc u v ⊆ Ico 0 T from fun _ hu' => ⟨hu.trans hu'.1,hu'.2.trans_lt hv⟩)).continuousWithinAt
  have hpc (n : ℕ) : ContinuousOn (p n) (Icc u v) :=
    (continuousOn_const.mul ((coord (j+n)).continuous.comp_continuousOn hZc)).pow 2
  have hFc (n : ℕ) : ContinuousOn (F n) (Icc u v) :=
    continuousOn_finset_sum _ (fun l _ => hpc l)
  have hfin (n : ℕ) : (∫ t in u..v, F n t) ≤ (1-μ)⁻¹*(Q*μ^j) := by
    unfold F
    rw [intervalIntegral.integral_finset_sum (fun l _ => (hpc l).intervalIntegrable_of_Icc huv)]
    have hh := Finset.sum_le_sum
      (fun l (_ : l ∈ Finset.range n) => hI (j+l) (Nat.le_add_right _ _))
    refine hh.trans ?_
    simp only [pow_add,← Finset.mul_sum]
    have hg := (summable_geometric_of_lt_one hμ hμ1).sum_le_tsum (Finset.range n)
      (fun l _ => pow_nonneg hμ l)
    rw [tsum_geometric_of_lt_one hμ hμ1] at hg
    simpa only [mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left hg (mul_nonneg hQ (pow_nonneg hμ j))
  have htot (t : ℝ) (ht : t ∈ Icc u v) (n : ℕ) : ‖F n t‖ ≤ M^2 := by
    have hF0 : 0 ≤ F n t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    have hf := (hp t).sum_le_tsum (Finset.range n) (fun l _ => sq_nonneg _)
    rw [← hB] at hf
    have he := frozenTailEnergy_physical_remainder hμ hμ1.le j (Z t)
    rw [terminalPhysicalScale_norm_conserved hμ hμ1.le hZ ⟨hu.trans ht.1,ht.2.trans_lt hv⟩] at he
    exact hf.trans (he.le.trans (sub_le_self _ (Finset.sum_nonneg (fun l _ =>
      mul_nonneg (pow_nonneg hμ l) (sq_nonneg _)))))
  have hFint (n : ℕ) : IntervalIntegrable (F n) volume u v :=
    (hFc n).intervalIntegrable_of_Icc huv
  have hlim : Tendsto (fun n => ∫ t in u..v, F n t) atTop (𝓝 (∫ t in u..v, B t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (fun _ => M^2)
    · exact Eventually.of_forall fun n => by
        simpa only [uIoc_of_le huv] using (hFint n).1.1
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t ht => by
        rw [uIoc_of_le huv] at ht
        exact htot t ⟨ht.1.le,ht.2⟩ n
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ => by
        rw [hB]
        exact (hp t).hasSum.tendsto_sum_nat
  have hBi : IntervalIntegrable B volume u v := by
    have he : B = fun t => ‖terminalPhysicalScale μ hμ1.le (Z t)‖^2 -
        ∑ l ∈ Finset.range j, μ^l*(Z t l)^2 := by
      funext t
      exact frozenTailEnergy_physical_remainder hμ hμ1.le j (Z t)
    rw [he]
    exact (((continuous_norm.comp_continuousOn
      ((terminalPhysicalScale μ hμ1.le).continuous.comp_continuousOn hZc)).pow 2).sub
      (continuousOn_finset_sum _ (fun l _ => continuousOn_const.mul
        (((coord l).continuous.comp_continuousOn hZc).pow 2)))).intervalIntegrable_of_Icc huv
  have hmono := intervalIntegral.integral_mono_on (μ := volume) huv intervalIntegrable_const hBi hmon
  rw [intervalIntegral.integral_const,smul_eq_mul] at hmono
  exact hmono.trans (le_of_tendsto hlim (.of_forall hfin))

/-- The nondecreasing-tail version used in the cold-cone bootstrap. -/
theorem defectTail_bound_of_integrated_shells {μ T u v Q : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (j : ℕ)
    (hmon : ∀ t ∈ Icc u v, defectTail μ Z u j ≤ defectTail μ Z t j)
    (hQ : 0 ≤ Q)
    (hI : ∀ k ≥ j, (∫ t in u..v, (defectShell μ Z t k)^2) ≤ Q*μ^k) :
    (v-u)*defectTail μ Z u j ≤ (1-μ)⁻¹*(Q*μ^j) :=
  scalar_bound_of_integrated_shells hμ hμ1 hZ hu huv hv j hmon hQ hI

end Obukhov
