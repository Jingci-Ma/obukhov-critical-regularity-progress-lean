import Obukhov.PhysicalSaturationAllSigns

/-! Spatial summation of the quartic occupation bound gives the natural
geometric time scale for each physical suffix. -/
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

set_option maxHeartbeats 1600000 in
theorem physical_suffix_sq_occupation {μ T S : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hS : S ∈ Ico 0 T) (k : ℕ)
    {a : ℝ} (ha0 : 0 < a) (har : Real.sqrt μ < a^2) (ha1 : a^2 < 1) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    r * (∫ t in 0..S, (μ^(k+3)*frozenTailEnergy μ (k+3) (Z t))^2) ≤
      2*r^(k+3)*M^3*(5+r) * (1-a^2)⁻¹ * (1-r/a^2)⁻¹ := by
  intro r M
  let j := k+3
  let p := fun (i : ℕ) (t : ℝ) => (r^(j+i)*Z t (j+i))^2
  let F := fun (n : ℕ) (t : ℝ) => (∑ i ∈ Finset.range n, p i t)^2
  let B := fun t => μ^j*frozenTailEnergy μ j (Z t)
  let q := fun (i : ℕ) (t : ℝ) => r*(p i t/(a^i))^2
  let G : ℝ := (1-a^2)⁻¹
  let K : ℝ := 2*r^j*M^3*(5+r)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = μ := Real.sq_sqrt hμ0
  have hM : 0 ≤ M := norm_nonneg _
  have hG : 0 ≤ G := inv_nonneg.mpr (sub_nonneg.mpr ha1.le)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha20 : 0 ≤ a^2 := sq_nonneg _
  have hd0 : 0 ≤ r/a^2 := div_nonneg hr ha20
  have hd1 : r/a^2 < 1 := (div_lt_one (sq_pos_of_pos ha0)).mpr har
  have hsa := summable_geometric_of_lt_one ha20 ha1
  have hsd := summable_geometric_of_lt_one hd0 hd1
  have hp (t : ℝ) : Summable (fun i => p i t) := by
    rw [show (fun i => p i t) = (fun i => (terminalPhysicalScale μ hμ1 (Z t) (i+j))^2)
      by funext i; rw [Nat.add_comm i j]; rfl]
    exact (summable_nat_add_iff j).2 (summable_sq _)
  have hB (t : ℝ) : B t = ∑' i, p i t := by
    dsimp [B, frozenTailEnergy]
    rw [← tsum_mul_left]
    congr 1
    funext i
    dsimp [p]
    rw [mul_pow,← pow_mul,Nat.mul_comm (j+i) 2,pow_mul,hr2,pow_add]
    ring
  have htotal (t : ℝ) (ht : t ∈ Icc 0 S) (n : ℕ) : (∑ i ∈ Finset.range n,p i t) ≤ M^2 := by
    have h := (hp t).sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg _)
    rw [← hB t] at h
    have hh := frozenTailEnergy_physical_remainder hμ0 hμ1 j (Z t)
    rw [terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ ⟨ht.1,ht.2.trans_lt hS.2⟩] at hh
    exact h.trans (hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun _ _ => by positivity))))
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht => ((hZ t ⟨ht.1,ht.2.trans_lt hS.2⟩).mono
    (fun _ hu => ⟨hu.1,hu.2.trans_lt hS.2⟩)).continuousWithinAt
  have hpc (i : ℕ) : ContinuousOn (p i) (Icc 0 S) :=
    (continuousOn_const.mul ((coord (j+i)).continuous.comp_continuousOn hc)).pow 2
  have hFc (n : ℕ) : ContinuousOn (F n) (Icc 0 S) :=
    (continuousOn_finset_sum (Finset.range n) (fun i _ => hpc i)).pow 2
  have hqc (i : ℕ) : ContinuousOn (q i) (Icc 0 S) :=
    continuousOn_const.mul (((hpc i).div_const (a^i)).pow 2)
  have hcs (t : ℝ) (n : ℕ) : r*F n t ≤ G*(∑ i ∈ Finset.range n,q i t) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun i => a^i) (fun i => p i t/(a^i))
    have he i : a^i*(p i t/(a^i)) = p i t := by field_simp
    simp_rw [he] at hh
    have hA : (∑ i ∈ Finset.range n,(a^i)^2) ≤ G := by
      have hhA := hsa.sum_le_tsum (Finset.range n) (fun i _ => pow_nonneg ha20 i)
      rw [tsum_geometric_of_lt_one ha20 ha1] at hhA
      simpa only [pow_right_comm a] using hhA
    have hsum : 0 ≤ ∑ i ∈ Finset.range n,(p i t/(a^i))^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h0 := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hA hsum)) hr
    dsimp [F,q]
    rw [← Finset.mul_sum]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h0
  have hqi (i : ℕ) : (∫ t in 0..S,q i t) ≤ K*(r/a^2)^i := by
    have h := physical_l4_occupation hμ0 hμ1 hZ hS (k+i)
    change r*(∫ t in 0..S, (r^(k+i+3)*Z t (k+i+3))^4) ≤ 2*r^(k+i+3)*M^3*(5+r) at h
    rw [Nat.add_right_comm k i 3] at h
    have hq_def (t : ℝ) : q i t = ((a^2)^i)⁻¹ * (r*(r^(j+i)*Z t (j+i))^4) := by
      dsimp only [q,p]
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i 2, pow_mul]
      rw [div_eq_mul_inv]
      ring
    simp_rw [hq_def]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg ha20 i))
    calc
      _ ≤ ((a^2)^i)⁻¹ * (2*r^(j+i)*M^3*(5+r)) := hh
      _ = _ := by dsimp only [K]; rw [div_pow,pow_add,div_eq_mul_inv]; ring
  have hfinite (n : ℕ) :
      r * (∫ t in 0..S,F n t) ≤ K*G*(1-r/a^2)⁻¹ := by
    have hi : (∫ t in 0..S, r*F n t) ≤ (∫ t in 0..S, G*(∑ i ∈ Finset.range n,q i t)) := intervalIntegral.integral_mono_on (μ := volume) hS.1
      ((continuousOn_const.mul (hFc n)).intervalIntegrable_of_Icc hS.1)
      ((continuousOn_const.mul (continuousOn_finset_sum (Finset.range n) (fun i _ => hqc i))).intervalIntegrable_of_Icc hS.1)
      (fun t _ => hcs t n)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum (fun i _ => (hqc i).intervalIntegrable_of_Icc hS.1)] at hi
    refine hi.trans ?_
    have hqsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hqi i)
    rw [← Finset.mul_sum] at hqsum
    have hgeom := hsd.sum_le_tsum (Finset.range n) (fun i _ => pow_nonneg hd0 i)
    rw [tsum_geometric_of_lt_one hd0 hd1] at hgeom
    exact (mul_le_mul_of_nonneg_left
        (hqsum.trans (mul_le_mul_of_nonneg_left hgeom hK)) hG).trans_eq (by ring)
  have hlim : Tendsto (fun n => ∫ t in 0..S,F n t) atTop (𝓝 (∫ t in 0..S,(B t)^2)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (fun _ => (M^2)^2)
    · exact Eventually.of_forall fun n => by
        rw [uIoc_of_le hS.1]
        exact ((hFc n).intervalIntegrable_of_Icc (μ := volume) hS.1).1.1
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t ht => by
        rw [uIoc_of_le hS.1] at ht
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (htotal t ⟨ht.1.le,ht.2⟩ n) 2
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ => by
        rw [hB t]
        exact (hp t).hasSum.tendsto_sum_nat.pow 2
  exact le_of_tendsto (tendsto_const_nhds.mul hlim) (Eventually.of_forall hfinite)

end Obukhov
