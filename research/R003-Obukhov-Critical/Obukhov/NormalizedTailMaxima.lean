import Obukhov.ConeSupBootstrap
import Obukhov.DefectTailBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace Obukhov

theorem normalizedTail_eq_inner {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) :
    frozenTailEnergy μ j z = ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) z, z⟫_ℝ := by
  rw [inner_wmul]
  let f (k : ℕ) := tailWt μ j k * z k * z k
  change frozenTailEnergy μ j z = ∑' k, f k
  have hs := summable_wsq (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) z z
  have h := hs.sum_add_tsum_nat_add j
  change (∑ k ∈ Finset.range j, f k) + (∑' k, f (k+j)) = ∑' k, f k at h
  have h0 : (∑ k ∈ Finset.range j, f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [f, tailWt, (not_le_of_gt (Finset.mem_range.mp hk))]
  rw [h0, zero_add] at h
  rw [← h]
  unfold frozenTailEnergy
  congr 1
  funext n
  unfold f
  simp only [tailWt, show j ≤ n+j by omega, if_true, Nat.add_sub_cancel]
  rw [Nat.add_comm j]
  ring

/-- Differentiability of the normalized physical suffix before the endpoint. -/
theorem frozenTailEnergy_hasDerivAt {μ T t : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ht : t ∈ Ioo 0 T) (k : ℕ) :
    HasDerivAt (fun u => frozenTailEnergy μ (k+1) (Z u))
      (-2*(Z t k*(Z t (k+1))^2)) t := by
  let b := (t+T)/2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hD (u : ℝ) (hu : u ∈ Icc 0 b) : HasDerivWithinAt Z (F μ (Z u)) (Icc 0 b) u :=
    (hZ u ⟨hu.1,hu.2.trans_lt hbT⟩).mono
      (show Icc 0 b ⊆ Ico 0 T from fun _ hv => ⟨hv.1,hv.2.trans_lt hbT⟩)
  have hh := (tail_energy_deriv hμ0 hμ1 hD (j := k+1) (by omega) t
    ⟨ht.1.le,htb.le⟩).hasDerivAt (Icc_mem_nhds ht.1 htb)
  rw [Nat.add_sub_cancel] at hh
  simpa only [normalizedTail_eq_inner hμ0 hμ1] using hh

/-- Exact derivative of the normalized tail on a proper horizon. -/
theorem normalizedTail_deriv {μ T S t : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ht : t ∈ Ioo 0 T) (k : ℕ) :
    HasDerivAt (fun u => properConeTail μ S Z u (k+1))
      (2*(S-t)*((S-t)*(-Z t k)*(Z t (k+1))^2-
        frozenTailEnergy μ (k+1) (Z t))) t := by
  have hE := frozenTailEnergy_hasDerivAt hμ0 hμ1 hZ ht k
  have hS : HasDerivAt (fun u => (S-u)^2) (-2*(S-t)) t := by
    convert ((hasDerivAt_id t).const_sub S).pow 2 using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    ring
  convert hS.mul hE using 1
  ring

/-- A positive normalized-tail maximum must be fed by a negative
predecessor of dimensionless amplitude at least one. This identity
retains the exact ratio between the boundary-shell square and its suffix. -/
theorem normalizedTail_maximum_charge {μ T S t : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ht : t ∈ Ioo 0 T) (htS : t < S) (k : ℕ)
    (hmax : IsLocalMax (fun u => properConeTail μ S Z u (k+1)) t)
    (hE : 0 < frozenTailEnergy μ (k+1) (Z t)) :
    frozenTailEnergy μ (k+1) (Z t) = (S-t)*(-Z t k)*(Z t (k+1))^2 ∧
      1 ≤ (S-t)*(-Z t k) := by
  have hd := hmax.hasDerivAt_eq_zero (normalizedTail_deriv hμ.le hμ1 hZ ht k)
  have htime : 0 < S-t := sub_pos.mpr htS
  have he : frozenTailEnergy μ (k+1) (Z t) = (S-t)*(-Z t k)*(Z t (k+1))^2 := by
    have hn := mul_eq_zero.mp hd
    rcases hn with h|h
    · exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) htime.ne' h).elim
    · linarith only [h]
  have hcoord : (Z t (k+1))^2 ≤ frozenTailEnergy μ (k+1) (Z t) := by
    have hh := defectShell_sq_le_tail hμ.le hμ1 Z t (k+1)
    unfold defectShell defectTail at hh
    rw [neg_mul,neg_sq,mul_pow,←pow_mul,Nat.mul_comm (k+1) 2,pow_mul,Real.sq_sqrt hμ.le] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hμ _)
  have hsq : 0 < (Z t (k+1))^2 := by
    by_contra! ha
    have hz := le_antisymm ha (sq_nonneg _)
    rw [hz,mul_zero] at he
    exact hE.ne' he
  refine ⟨he,?_⟩
  apply le_of_mul_le_mul_right ?_ hsq
  rwa [one_mul,←he]

end Obukhov
