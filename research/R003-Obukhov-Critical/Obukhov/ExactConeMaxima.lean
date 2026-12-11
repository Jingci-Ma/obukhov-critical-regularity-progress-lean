import Obukhov.NormalizedTailMaxima
import Mathlib.Topology.UniformSpace.Dini

open Set Filter
open scoped Topology
noncomputable section
namespace Obukhov

/-- The normalized suffix peels off its boundary coordinate exactly. -/
theorem frozenTailEnergy_peel {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) (z : L2) :
    frozenTailEnergy μ j z = (z j)^2 + μ*frozenTailEnergy μ (j+1) z := by
  have hs₀ : Summable (fun n : ℕ => (z (j+n))^2) := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  have hs : Summable (fun n : ℕ => μ^n*(z (j+n))^2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs₀
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ hμ1) (sq_nonneg _)).trans_eq (one_mul _)
  unfold frozenTailEnergy
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero,one_mul,add_zero]
  congr 1
  congr 1
  funext n
  rw [pow_succ', show j+(n+1) = j+1+n by omega]
  ring

/-- At a temporal local maximum which also dominates the next suffix,
the predecessor has bounded dimensionless amplitude while the
successor carries at least the fraction `1-μ` of the maximal suffix.
The predecessor's bound is independent of the maximum's size. -/
theorem maximum_charge_spatial_bounds {μ T S t : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ht : t ∈ Ioo 0 T) (htS : t < S) (k : ℕ)
    (hmax : IsLocalMax (fun u => properConeTail μ S Z u (k+1)) t)
    (hE : 0 < frozenTailEnergy μ (k+1) (Z t))
    (hnext : properConeTail μ S Z t (k+2) ≤ properConeTail μ S Z t (k+1)) :
    1 ≤ (S-t)*(-Z t k) ∧ (S-t)*(-Z t k) ≤ (1-μ)⁻¹ ∧
      (1-μ)*properConeTail μ S Z t (k+1) ≤ ((S-t)*Z t (k+1))^2 := by
  have hA : 0 < S-t := sub_pos.mpr htS
  have hμp : 0 < 1-μ := sub_pos.mpr hμ1
  obtain ⟨he,hcharge⟩ := normalizedTail_maximum_charge hμ hμ1.le hZ ht htS k hmax hE
  have hn : frozenTailEnergy μ (k+2) (Z t) ≤ frozenTailEnergy μ (k+1) (Z t) :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hA)).mp hnext
  have hp := frozenTailEnergy_peel hμ.le hμ1.le (k+1) (Z t)
  have hl : (1-μ)*frozenTailEnergy μ (k+1) (Z t) ≤ (Z t (k+1))^2 := by
    nlinarith only [hp,mul_le_mul_of_nonneg_left hn hμ.le]
  have hy : 0 < (Z t (k+1))^2 := (mul_pos hμp hE).trans_le hl
  refine ⟨hcharge,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hy).mp
    rw [←he]
    apply (le_inv_mul_iff₀ hμp).2
    exact hl
  · unfold properConeTail
    calc
      _ = (S-t)^2*((1-μ)*frozenTailEnergy μ (k+1) (Z t)) := by ring
      _ ≤ (S-t)^2*(Z t (k+1))^2 := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm

/-- Compact proper time intervals have uniformly small unweighted
square tails, without any uniform control at the terminal time. -/
theorem proper_uniform_square_tail {s S : ℝ} {Z : ℝ → L2}
    (hZ : ContinuousOn Z (Icc s S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc s S, (∑' k : ℕ, (Z t (j+k))^2) < ε := by
  let p := fun j (t : ℝ) => ∑ i ∈ Finset.range j, (Z t i)^2
  have hc (j : ℕ) : ContinuousOn (p j) (Icc s S) :=
    continuousOn_finset_sum _ (fun i _ => ((coord i).continuous.comp_continuousOn hZ).pow 2)
  have hm (t : ℝ) (_ : t ∈ Icc s S) : Monotone (fun j => p j t) := by
    apply monotone_nat_of_le_succ
    intro j
    simp only [p,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hf (t : ℝ) (_ : t ∈ Icc s S) : Tendsto (fun j => p j t) atTop (𝓝 (‖Z t‖^2)) := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq (Z t)).hasSum.tendsto_sum_nat
  have hUni := Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hc hm (hZ.norm.pow 2) hf
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hUni) ε hε)
  refine ⟨J,fun j hj t ht => ?_⟩
  have hd := hJ j hj t ht
  have he := (summable_sq (Z t)).sum_add_tsum_nat_add j
  simp_rw [Nat.add_comm _ j] at he
  rw [← norm_sq_eq_tsum] at he
  rw [Real.dist_eq] at hd
  have hh := (le_abs_self _).trans_lt hd
  dsimp [p] at hh
  linarith only [he,hh]

/-- A positive proper cone supremum is a true maximum in both time and
shell index. The time does not lie at the zero-weight right endpoint. -/
theorem proper_cone_pos_sup_attained {μ s S : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hs : s < S) {Z : ℝ → L2} (hZ : ContinuousOn Z (Icc s S))
    {v : ℝ} (hv : v ∈ Ico s S) (m : ℕ) (hpos : 0 < properConeTail μ S Z v m) :
    ∃ t ∈ Ico s S, ∃ j, properConeTail μ S Z t j = properConeSup μ s S Z := by
  let P := properConeTail μ S Z v m
  have hτ : 0 < (S-s)^2 := sq_pos_of_pos (sub_pos.mpr hs)
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail hZ (div_pos hpos hτ)
  let N := max J (m+1)
  have hsmall (j : ℕ) (hj : N ≤ j) (t : ℝ) (ht : t ∈ Icc s S) :
      properConeTail μ S Z t j < P := by
    have hE : 0 ≤ frozenTailEnergy μ j (Z t) := tsum_nonneg fun _ => by positivity
    have htail := (frozenTailEnergy_le_critical_tail hμ hμ1 j (Z t)).trans_lt
      (hJ j ((le_max_left _ _).trans hj) t ht)
    have hτ2 : (S-t)^2 ≤ (S-s)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 _) 2
    unfold properConeTail
    exact ((mul_le_mul_of_nonneg_right hτ2 hE).trans_lt
      (mul_lt_mul_of_pos_left htail hτ)).trans_eq (mul_div_cancel₀ P hτ.ne')
  have htmax (j : ℕ) :
      ∃ t ∈ Icc s S, IsMaxOn (fun t => properConeTail μ S Z t j) (Icc s S) t := by
    apply isCompact_Icc.exists_isMaxOn ⟨s,left_mem_Icc.mpr hs.le⟩
    unfold properConeTail
    simp_rw [normalizedTail_eq_inner hμ hμ1]
    have hlin : ContinuousOn (fun t => wmul (tailWt μ j) (abs_tailWt_le hμ hμ1 j) (Z t))
        (Icc s S) := (wmul _ _).continuous.comp_continuousOn hZ
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn.mul (hlin.inner hZ)
  choose t ht ht' using htmax
  have hm : m ∈ Finset.range N := Finset.mem_range.2
    ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
  obtain ⟨j,hj,hmax⟩ := (Finset.range N).exists_max_image
    (fun i => properConeTail μ S Z (t i) i) ⟨m,hm⟩
  have had : P ≤ properConeTail μ S Z (t j) j :=
    (ht' m (Ico_subset_Icc_self hv)).trans (hmax m hm)
  have htS : t j < S := by
    rcases (ht j).2.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [heq,show properConeTail μ S Z S j = 0 by simp [properConeTail]] at had
      exact (not_le_of_gt hpos) had
  have hjt : t j ∈ Ico s S := ⟨(ht j).1,htS⟩
  have hc (u : ℝ) (hu : u ∈ Ico s S) (i : ℕ) :
      properConeTail μ S Z u i ≤ properConeTail μ S Z (t j) j := by
    by_cases hi : i < N
    · exact (ht' i (Ico_subset_Icc_self hu)).trans (hmax i (Finset.mem_range.2 hi))
    · exact (hsmall i (not_lt.mp hi) u (Ico_subset_Icc_self hu)).le.trans had
  refine ⟨t j,hjt,j,le_antisymm ((proper_cone_sup_controls hμ hμ1 hs hZ).2 _ hjt _) ?_⟩
  apply csSup_le ⟨_,mem_range_self (⟨v,hv⟩,m)⟩
  rintro _ ⟨⟨⟨u,hu⟩,i⟩,rfl⟩
  exact hc u hu i

end Obukhov
