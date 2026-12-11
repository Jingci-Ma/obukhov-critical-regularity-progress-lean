import Obukhov.FrozenAheadVariable
import Obukhov.TerminalTrace

/-! The full signed terminal trace is square summable after discounting only
the exposure in excess of the freely chosen slow-cap envelope. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Obukhov

private lemma terminalLate_sq_summable {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : Summable fun n : ℕ => μ^n*(z (j+n))^2 := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ0 hμ1) (sq_nonneg _)).trans_eq (one_mul _)

/-- Shift all-sign tail Grönwall to an arbitrary proper anchor. -/
theorem frozenTailEnergy_le_late_exposure {μ T : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ) :
    frozenTailEnergy μ (k+1) (Z v) ≤ frozenTailEnergy μ (k+1) (Z u) *
      Real.exp (2*(∫ s in u..v, negPart (Z s) k)) := by
  let Y := fun s => Z (s+u)
  have hmaps : MapsTo (fun s => s+u) (Ico 0 (T-u)) (Ico 0 T) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hY : IsPreterminalSolution μ (T-u) Y := by
    intro s hs
    have hs' : HasDerivWithinAt (fun r : ℝ => r+u) 1 (Ico 0 (T-u)) s := by
      simpa using (hasDerivWithinAt_id s (Ico 0 (T-u))).add_const u
    have hh := (hZ (s+u) (hmaps hs)).scomp s hs' hmaps
    simpa [Y, Function.comp_def] using hh
  have ht : v-u ∈ Ico 0 (T-u) := ⟨sub_nonneg.mpr huv, sub_lt_sub_right hv _⟩
  have h := frozenTailEnergy_le_exposure hμ0 hμ1 hY ht k
  have he : negExposure Y k (v-u) = ∫ s in u..v, negPart (Z s) k := by
    unfold negExposure
    change (∫ s in (0 : ℝ)..v-u, (fun r => negPart (Z r) k) (s+u)) = _
    simpa using (intervalIntegral.integral_comp_add_right (f := fun r => negPart (Z r) k)
      (a := (0 : ℝ)) (b := v-u) u)
  simpa [Y,he] using h

/-- Any late exposure envelope gives a weighted terminal trace bound. There is
no requirement that the solution stays negative near the terminal time. -/
theorem terminal_trace_sq_discount_late {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {V : ℕ → ℝ} (hV : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (V k)))
    (H C : ℕ → ℝ) (hH : Monotone H)
    (hw : Summable fun k : ℕ => (Real.exp (H (k-1)) * Z 0 k)^2)
    (hC : ∀ k t, t ∈ Ico 0 T → negExposure Z k t ≤ H k+C k) :
    Summable (fun k : ℕ => (Real.exp (-(C k)) * V (k+1))^2) ∧
      (∑' k : ℕ, (Real.exp (-(C k)) * V (k+1))^2) ≤
        (1-μ)⁻¹ * ∑' k : ℕ, (Real.exp (H k) * Z 0 (k+1))^2 := by
  let W : L2 := ⟨fun i => Real.exp (H (i-1))*Z 0 i, (memℓp_two_iff _).mpr hw⟩
  have hPow (x a : ℝ) : (Real.exp x*a)^2 = Real.exp (2*x)*a^2 := by
    rw [mul_pow, pow_two (Real.exp x), ← Real.exp_add]
    congr 2
    ring
  have hweighted (k : ℕ) :
      frozenTailEnergy μ (k+1) (Z 0) * Real.exp (2*H k) ≤ frozenTailEnergy μ (k+1) W := by
    unfold frozenTailEnergy
    rw [← tsum_mul_right]
    refine ((terminalLate_sq_summable hμ0 hμ1.le (k+1) (Z 0)).mul_right _).tsum_le_tsum
      (fun n => ?_) (terminalLate_sq_summable hμ0 hμ1.le (k+1) W)
    have hm := hH (show k ≤ k+1+n-1 by omega)
    have he := Real.exp_le_exp.mpr (show 2*H k ≤ 2*H (k+1+n-1) by linarith)
    change μ^n*(Z 0 (k+1+n))^2*Real.exp (2*H k) ≤
      μ^n*(Real.exp (H (k+1+n-1))*Z 0 (k+1+n))^2
    rw [hPow]
    have hm' := mul_le_mul_of_nonneg_left he
      (show 0 ≤ μ^n*(Z 0 (k+1+n))^2 from mul_nonneg (pow_nonneg hμ0 _) (sq_nonneg _))
    simpa [mul_left_comm,mul_comm] using hm'
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hbound (k : ℕ) : (Real.exp (-(C k))*V (k+1))^2 ≤ frozenTailEnergy μ (k+1) W := by
    apply le_of_tendsto (((tendsto_const_nhds (x := Real.exp (-(C k)))).mul (hV (k+1))).pow 2)
    have hm : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico 0 T := eventually_mem_nhdsWithin
    filter_upwards [hm] with t ht
    have hsite : (Z t (k+1))^2 ≤ frozenTailEnergy μ (k+1) (Z t) := by
      simpa [frozenTailEnergy] using
        (terminalLate_sq_summable hμ0 hμ1.le (k+1) (Z t)).le_tsum 0 (fun _ _ => by positivity)
    have htE := frozenTailEnergy_le_exposure hμ0 hμ1.le hZ ht k
    have hE0 : 0 ≤ frozenTailEnergy μ (k+1) (Z 0) := tsum_nonneg (fun _ => by positivity)
    have hExp := Real.exp_le_exp.mpr (show 2*negExposure Z k t ≤ 2*(H k+C k) by linarith [hC k t ht])
    rw [hPow]
    calc
      _ ≤ Real.exp (2 * -(C k)) *
          (frozenTailEnergy μ (k+1) (Z 0)*Real.exp (2*(H k+C k))) :=
        mul_le_mul_of_nonneg_left ((hsite.trans htE).trans (mul_le_mul_of_nonneg_left hExp hE0))
          (Real.exp_nonneg _)
      _ = frozenTailEnergy μ (k+1) (Z 0)*Real.exp (2*H k) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := hweighted k
  obtain ⟨hS,hB⟩ := frozenTailEnergy_sum_le hμ0 hμ1 1 W
  have hS' : Summable (fun k : ℕ => frozenTailEnergy μ (k+1) W) := by
    simpa only [Nat.add_comm 1] using hS
  have hSS := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hbound hS'
  refine ⟨hSS,(hSS.tsum_le_tsum hbound hS').trans ?_⟩
  rw [tsum_geometric_of_lt_one hμ0 hμ1] at hB
  convert hB using 2
  · funext i
    rw [Nat.add_comm i 1]
  · congr 1
    funext i
    change _ = (Real.exp (H (1+i-1))*Z 0 (1+i))^2
    rw [Nat.add_comm 1 i, Nat.add_sub_cancel]

/-- A genuine post-hit bound, allowing different residual exposure caps at
different shells. A bounded-cap subsequence therefore contributes an
unweighted square-summable subsequence of the terminal trace. -/
theorem terminal_trace_sq_discount_after_variableHit {μ T : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {V : ℕ → ℝ} (hV : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (V k)))
    (H C : ℕ → ℝ) (hH : Monotone H)
    (hw : Summable fun k : ℕ => (Real.exp (H (k-1)) * Z 0 k)^2)
    (τ : ℕ → ℝ) (hτ : ∀ k, VariableExposureHit H Z T k (τ k))
    (hC0 : ∀ k, 0 ≤ C k)
    (hC : ∀ k t, t ∈ Ico 0 T → τ k ≤ t →
      (∫ s in τ k..t, negPart (Z s) k) ≤ C k) :
    Summable (fun k : ℕ => (Real.exp (-(C k)) * V (k+1))^2) ∧
      (∑' k : ℕ, (Real.exp (-(C k)) * V (k+1))^2) ≤
        (1-μ)⁻¹ * ∑' k : ℕ, (Real.exp (H k) * Z 0 (k+1))^2 := by
  apply terminal_trace_sq_discount_late hμ0 hμ1 hT hZ hV H C hH hw
  intro k t ht
  rcases lt_or_ge t (τ k) with hlt | hge
  · exact (hτ k).2.2 t ⟨ht.1,hlt⟩ |>.le.trans (le_add_of_nonneg_right (hC0 k))
  have hu := (hτ k).1.1
  have hc : ContinuousOn Z (Icc 0 t) :=
    fun s hs => ((hZ s ⟨hs.1,hs.2.trans_lt ht.2⟩).mono
      (fun _ hs => ⟨hs.1,hs.2.trans_lt ht.2⟩)).continuousWithinAt
  have hn : ContinuousOn (fun s => negPart (Z s) k) (Icc 0 t) := by
    unfold negPart
    have hh : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact hh.comp_continuousOn (((coord k).continuous.comp_continuousOn hc).neg.prodMk continuousOn_const)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume)
    ((hn.mono (Icc_subset_Icc_right hge)).intervalIntegrable_of_Icc hu)
    ((hn.mono (Icc_subset_Icc_left hu)).intervalIntegrable_of_Icc hge)
  change negExposure Z k (τ k) + (∫ s in τ k..t, negPart (Z s) k) = negExposure Z k t at hs
  rw [← hs, (hτ k).2.1]
  exact add_le_add_left (hC k t ht hge) _

/-- The physical tail equals conserved energy minus a finite physical prefix. -/
theorem frozenTailEnergy_physical_remainder {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) :
    μ^j * frozenTailEnergy μ j z =
      ‖terminalPhysicalScale μ hμ1 z‖^2 - ∑ i ∈ Finset.range j, μ^i * (z i)^2 := by
  rw [terminalPhysicalScale_sq hμ0 hμ1]
  have h := (terminalLate_sq_summable hμ0 hμ1 0 z).sum_add_tsum_nat_add j
  simp only [zero_add] at h
  have he : μ^j * frozenTailEnergy μ j z = ∑' k : ℕ, μ^(k+j)*(z (k+j))^2 := by
    rw [frozenTailEnergy, ← tsum_mul_left]
    congr 1
    funext k
    rw [pow_add, Nat.add_comm k j]
    ring
  rw [he]
  linarith only [h]

/-- A positive physical defect lower-bounds the multiplicative growth
needed at every shell, irrespective of the signs near the terminal time. -/
theorem terminal_defect_le_exposure_amplification {μ T d : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {V : ℕ → ℝ} (hV : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (V k)))
    (hdef : ∀ j, d ≤ ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 -
      ∑ i ∈ Finset.range j, μ^i * (V i)^2)
    (k : ℕ) {A : ℝ} (hA : ∀ t ∈ Ico 0 T, negExposure Z k t ≤ A) :
    d ≤ μ^(k+1) * frozenTailEnergy μ (k+1) (Z 0) * Real.exp (2*A) := by
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  refine (hdef (k+1)).trans (le_of_tendsto (x := 𝓝[Ico 0 T] T) (f := fun t =>
    ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 -
      ∑ i ∈ Finset.range (k+1), μ^i * (Z t i)^2) ?_ ?_)
  · exact tendsto_const_nhds.sub
      (tendsto_finset_sum _ (fun i _ => tendsto_const_nhds.mul ((hV i).pow 2)))
  · have hm : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico 0 T := eventually_mem_nhdsWithin
    filter_upwards [hm] with t ht
    rw [← terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ ht,
      ← frozenTailEnergy_physical_remainder hμ0 hμ1]
    have h := frozenTailEnergy_le_exposure hμ0 hμ1 hZ ht k
    have h0 : 0 ≤ frozenTailEnergy μ (k+1) (Z 0) := tsum_nonneg (fun _ => by positivity)
    have he := Real.exp_le_exp.mpr (show 2*negExposure Z k t ≤ 2*A by linarith [hA t ht])
    have hr := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left he h0)) (pow_nonneg hμ0 (k+1))
    exact hr.trans_eq (mul_assoc _ _ _).symm

end Obukhov
