import Obukhov.AstraPatch
import Obukhov.AstraTransfer
import Obukhov.FrozenAhead
import Obukhov.TerminalTrace

open Filter Set MeasureTheory
open scoped Topology Real Interval
noncomputable section
namespace Obukhov.Astra

variable {μ T : ℝ} {Z : ℝ → L2}

/-- A direct consequence of the pre-existing exposure continuation theorem. -/
theorem high_shells (hμ : 0 < μ) (hm : μ ≤ 1) (hT : 0 < T)
    (hZ : IsPreterminalSolution μ T Z) (hn : ¬ Extends μ T Z) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ j : ℕ in atTop, ∃ t ∈ Ico 0 T, A < X Z j t := by
  rw [eventually_atTop]
  by_contra! h
  apply hn
  apply extend_of_cofinal_exposure hμ hm hT (mul_pos hT hA) hZ
  intro N
  obtain ⟨j,hj,hcap⟩ := h N
  refine ⟨j+2,by omega,fun t ht => ?_⟩
  have hc : ContinuousOn (fun u => negPart (Z u) (j+2)) (Icc 0 t) :=
    (continuous_fst.max continuous_snd).comp_continuousOn
      ((X_cont hZ le_rfl ht.2 j).prodMk (continuousOn_const (c := (0:ℝ))))
  have h1 := integral_upper ht.1 hc (L := A)
    (fun u hu => max_le (hcap u ⟨hu.1,hu.2.trans_lt ht.2⟩) hA.le)
  rw [sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right ht.2.le hA.le)

theorem actual_records (hμ : 0 < μ) (hm : μ ≤ 1) (hT : 0 < T)
    (hZ : IsPreterminalSolution μ T Z) (hn : ¬ Extends μ T Z) (hc : CompactTail T Z) :
    Records T Z := by
  obtain ⟨D,hD,hd⟩ := preterminal_negPart_physical hμ hm hZ
  apply make_records hZ hc
  · intro L
    have hr := Real.sqrt_pos_of_pos hμ
    have hr1 : √μ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm
    refine ⟨D/(√μ)^(L+2),fun j hj t ht => ?_⟩
    apply (le_max_left (X Z j t) 0).trans
    apply (le_div_iff₀ (pow_pos hr _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1
      (show j+2 ≤ L+2 by omega)) (le_max_right _ _)).trans (hd t ht (j+2))
  · intro A
    obtain ⟨j,t,ht,hjt⟩ := (high_shells hμ hm hT hZ hn
      (zero_lt_one.trans_le (le_max_right A 1))).exists
    exact ⟨j,t,ht,(le_max_left _ _).trans_lt hjt⟩

theorem cold_energy (hμ : 0 < μ) (hm : μ < 1) (k : ℕ) (t : ℝ)
    (hc : ∀ j ≥ k, 0 < X Z j t ∧ X Z j t ≤ 1) :
    frozenTailEnergy μ (k+2) (Z t) ≤ (1-μ)⁻¹ := by
  have hd (n : ℕ) : μ^n*(Z t (k+2+n))^2 ≤ μ^n := by
    have h := hc (k+n) (by omega)
    have hh := pow_le_pow_left₀ h.1.le h.2 2
    rw [X,neg_sq,one_pow,show k+n+2=k+2+n by omega] at hh
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hμ.le _)).trans_eq (mul_one _)
  have hs := summable_geometric_of_lt_one hμ.le hm
  have h := Summable.of_nonneg_of_le (fun n => by positivity) hd hs
  exact (h.tsum_le_tsum hd hs).trans_eq (tsum_geometric_of_lt_one hμ.le hm)

/-- Only the physical rescaling is extended to T in this argument. -/
theorem physical_closure (hm : μ ≤ 1) (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hw : Tendsto (fun t => terminalPhysicalScale μ hm (Z t)) (𝓝[Ico 0 T] T) (𝓝 W)) :
    ∃ V : ℝ → L2, ContinuousOn V (Icc 0 T) ∧
      ∀ t ∈ Ico 0 T, V t = terminalPhysicalScale μ hm (Z t) := by
  let V := fun t => if t = T then W else terminalPhysicalScale μ hm (Z t)
  have hv (t : ℝ) (ht : t ∈ Ico 0 T) : V t = terminalPhysicalScale μ hm (Z t) :=
    if_neg ht.2.ne
  have hc : ContinuousOn V (Ico 0 T) :=
    ((terminalPhysicalScale μ hm).continuous.comp_continuousOn
      (show ContinuousOn Z (Ico 0 T) from fun t ht => (hZ t ht).continuousWithinAt)).congr hv
  refine ⟨V,fun t ht => ?_,hv⟩
  have hsub : Icc 0 T ⊆ insert T (Ico 0 T) := fun u hu => by
    rcases hu.2.eq_or_lt with he | hl
    · exact Or.inl he
    · exact Or.inr ⟨hu.1,hl⟩
  apply ContinuousWithinAt.mono _ hsub
  rw [continuousWithinAt_insert]
  rcases ht.2.eq_or_lt with he | hl
  · subst t
    unfold ContinuousWithinAt
    have heq : V T = W := if_pos rfl
    rw [heq]
    exact hw.congr' (eventually_mem_nhdsWithin.mono fun t ht => (hv t ht).symm)
  · exact hc t ⟨ht.1,hl⟩

theorem scaled_tail_eq (hμ : 0 ≤ μ) (hm : μ ≤ 1) (z : L2) (k : ℕ) :
    μ^k*frozenTailEnergy μ k z = ∑' n : ℕ, (terminalPhysicalScale μ hm z (k+n))^2 := by
  rw [frozenTailEnergy,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [terminalPhysicalScale_apply,mul_pow,←pow_mul,Nat.mul_comm (k+n) 2,pow_mul,Real.sq_sqrt hμ,
    pow_add,mul_assoc]

end Obukhov.Astra
