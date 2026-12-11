import Obukhov.FrozenAheadVariable

/-! A finite cubic flux budget before variable exposure activation. -/

open Set MeasureTheory
open scoped InnerProductSpace BigOperators

noncomputable section
namespace Obukhov

private lemma frozenTailTerms_summable {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : Summable fun n : ℕ => μ^n*(z (j+n))^2 := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ0 hμ1) (sq_nonneg _)).trans_eq (one_mul _)

private lemma frozenTailEnergy_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (j : ℕ) (z : L2) :
    0 ≤ frozenTailEnergy μ j z := tsum_nonneg fun _ => by positivity

private lemma frozenTailEnergy_coord_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : (z j)^2 ≤ frozenTailEnergy μ j z := by
  simpa using (frozenTailTerms_summable hμ0 hμ1 j z).le_tsum 0 (fun _ _ => by positivity)

private lemma frozenTailEnergy_eq_inner {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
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

theorem frozenTailEnergy_sub_eq_integral {μ T : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ) :
    frozenTailEnergy μ (k+1) (Z v) - frozenTailEnergy μ (k+1) (Z u) =
      ∫ s in u..v, -2 * (Z s k * (Z s (k+1))^2) := by
  have hD : ∀ t ∈ Icc 0 v, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 v) t :=
    fun t ht => (hZ t ⟨ht.1,ht.2.trans_lt hv⟩).mono
      (fun _ hs => ⟨hs.1,hs.2.trans_lt hv⟩)
  have hs : Icc u v ⊆ Icc 0 v := Icc_subset_Icc hu le_rfl
  have hc : ContinuousOn Z (Icc u v) :=
    fun t ht => ((hD t (hs ht)).mono hs).continuousWithinAt
  let E := fun s => frozenTailEnergy μ (k+1) (Z s)
  let f := fun s => -2*(Z s k*(Z s (k+1))^2)
  have hE : ContinuousOn E (Icc u v) := by
    simp only [E, frozenTailEnergy_eq_inner hμ0 hμ1]
    exact ((wmul _ _).continuous.comp_continuousOn hc).inner hc
  have hf : ContinuousOn f (Icc u v) := by
    exact continuousOn_const.mul (((coord k).continuous.comp_continuousOn hc).mul
      (((coord (k+1)).continuous.comp_continuousOn hc).pow 2))
  have hder : ∀ t ∈ Ioo u v, HasDerivAt E (f t) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 v := ⟨hu.trans_lt ht.1, ht.2⟩
    have h := tail_energy_deriv hμ0 hμ1 hD (j := k+1) (by omega) t (Ioo_subset_Icc_self ht')
    rw [Nat.add_sub_cancel] at h
    have h' := h.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    simpa only [E, f, frozenTailEnergy_eq_inner hμ0 hμ1] using h'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hE hder
    (hf.intervalIntegrable_of_Icc huv)).symm

/-- All preactivation intervals together transmit a summable absolute flux
to the right, in unweighted shell coordinates. -/
theorem preactivation_flux_summable {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (H : ℕ → ℝ) (hmono : Monotone H)
    (hw : Summable (fun i : ℕ => (Real.exp (H (i-1))*Z 0 i)^2))
    (N : ℕ) (τ : ℕ → ℝ) (hτ : ∀ i, τ i ∈ Ico 0 T)
    (hcap : ∀ i, negExposure Z (N+i) (τ i) ≤ H (N+i))
    (hneg : ∀ i, ∀ s ∈ Icc 0 (τ i), Z s (N+i) ≤ 0) :
    let D := fun i => frozenTailEnergy μ (N+i+1) (Z (τ i)) -
      frozenTailEnergy μ (N+i+1) (Z 0)
    (∀ i, 0 ≤ D i) ∧ Summable D ∧
      (∑' i, D i) ≤ (1-μ)⁻¹ * ∑' i : ℕ, (Real.exp (H (N+i))*Z 0 (N+i+1))^2 := by
  intro D
  let W : L2 := ⟨fun i => Real.exp (H (i-1))*Z 0 i, (memℓp_two_iff _).mpr hw⟩
  have hPow (x a : ℝ) : (Real.exp x*a)^2 = Real.exp (2*x)*a^2 := by
    rw [mul_pow, pow_two (Real.exp x), ← Real.exp_add]
    congr 2
    ring
  have h0 (i : ℕ) : 0 ≤ D i := by
    dsimp [D]
    rw [frozenTailEnergy_sub_eq_integral hμ0 hμ1.le hZ le_rfl (hτ i).1 (hτ i).2]
    refine intervalIntegral.integral_nonneg (hτ i).1 (fun s hs => ?_)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (hneg i s hs) (sq_nonneg _))
  have hbound (i : ℕ) : D i ≤ frozenTailEnergy μ (N+1+i) W := by
    let k := N+i
    have htail := frozenTailEnergy_le_exposure hμ0 hμ1.le hZ (hτ i) k
    have hb : frozenTailEnergy μ (k+1) (Z 0) * Real.exp (2*negExposure Z k (τ i)) ≤
        frozenTailEnergy μ (k+1) W := by
      unfold frozenTailEnergy
      rw [← tsum_mul_right]
      refine ((frozenTailTerms_summable hμ0 hμ1.le (k+1) (Z 0)).mul_right _).tsum_le_tsum
        (fun n => ?_) (frozenTailTerms_summable hμ0 hμ1.le (k+1) W)
      have hh : negExposure Z k (τ i) ≤ H (k+1+n-1) :=
        (hcap i).trans (hmono (by omega))
      have hExp := Real.exp_le_exp.mpr (show 2*negExposure Z k (τ i) ≤ 2*H (k+1+n-1) by linarith)
      change μ^n*(Z 0 (k+1+n))^2*Real.exp (2*negExposure Z k (τ i)) ≤
        μ^n*(Real.exp (H (k+1+n-1))*Z 0 (k+1+n))^2
      rw [hPow]
      have he := mul_le_mul_of_nonneg_left hExp
        (show 0 ≤ μ^n*(Z 0 (k+1+n))^2 from mul_nonneg (pow_nonneg hμ0 _) (sq_nonneg _))
      simpa [mul_left_comm,mul_comm] using he
    have hd : D i ≤ frozenTailEnergy μ (k+1) (Z (τ i)) :=
      sub_le_self _ (frozenTailEnergy_nonneg hμ0 _ _)
    simpa only [k, Nat.add_right_comm N i 1] using hd.trans (htail.trans hb)
  obtain ⟨hS,hB⟩ := frozenTailEnergy_sum_le hμ0 hμ1 (N+1) W
  have hD := Summable.of_nonneg_of_le h0 hbound hS
  refine ⟨h0,hD,(hD.tsum_le_tsum hbound hS).trans ?_⟩
  rw [tsum_geometric_of_lt_one hμ0 hμ1] at hB
  convert hB using 2
  congr 1
  funext i
  rw [Nat.add_right_comm N 1 i]
  rfl

private lemma flux_lift_onClosed {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1,ht.2.trans_lt hS⟩).mono (fun _ hs => ⟨hs.1,hs.2.trans_lt hS⟩)

private lemma flux_lift_negative_cont {S : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (k : ℕ) :
    ContinuousOn (fun t => negPart (Z t) k) (Icc 0 S) := by
  unfold negPart
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  exact hmax.comp_continuousOn (((coord k).continuous.comp_continuousOn hZc).neg.prodMk
      continuousOn_const)


private lemma flux_lift_split {S a b : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a + (∫ t in a..b, negPart (Z t) k) = negExposure Z k b := by
  have hn := flux_lift_negative_cont hZc k
  have h₁ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume 0 a :=
    (hn.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume a b :=
    (hn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂


private lemma flux_before_hit_pos {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hHit : VariableExposureHit (fun _ => H) Z T (j+2) τ)
    {s : ℝ} (hs : s ∈ Ico 0 τ) : 0 < -(Z s (j+2)) := by
  by_contra! hnonneg
  have hD := flux_lift_onClosed hZ hHit.1.2
  have hZc : ContinuousOn Z (Icc 0 τ) := fun t ht => (hD t ht).continuousWithinAt
  have hzero : (∫ t in s..τ, negPart (Z t) (j+2)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2.le] at ht
    have hsub := Icc_subset_Icc hs.1 ht.2
    have he := ahead_le hμ ht.1 (fun u hu => (hD u (hsub hu)).mono hsub) j
    exact max_eq_right (he.trans (mul_nonpos_of_nonpos_of_nonneg hnonneg (Real.exp_pos _).le))
  have h := flux_lift_split hZc hs.1 hs.2.le le_rfl (j+2)
  rw [hzero,add_zero,hHit.2.1] at h
  exact (hHit.2.2 s hs).ne h

private lemma flux_through_hit_nonneg {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hH : 0 < H)
    (hHit : VariableExposureHit (fun _ => H) Z T (j+2) τ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    0 ≤ -(Z s (j+2)) := by
  rcases hs.2.lt_or_eq with hlt | he
  · exact (flux_before_hit_pos hμ hZ hHit ⟨hs.1,hlt⟩).le
  subst s
  have hτ : 0 < τ := by
    have hτ0 := hHit.1.1
    by_contra! hh
    have hτ' := hτ0.antisymm hh
    have heq := hHit.2.1
    rw [← hτ'] at heq
    simp [negExposure] at heq
    linarith
  have hc : ContinuousOn (fun t => -(Z t (j+2))) (Icc 0 τ) :=
    (((coord (j+2)).continuous.comp_continuousOn fun t ht =>
      (flux_lift_onClosed hZ hHit.1.2 t ht).continuousWithinAt).neg)
  have hmem : τ ∈ closure (Ico 0 τ) := by
    rw [closure_Ico hτ.ne]; exact right_mem_Icc.mpr hτ.le
  exact ContinuousWithinAt.closure_le (f := fun _ => 0) (g := fun t => -(Z t (j+2))) hmem
    continuousWithinAt_const ((hc τ hs).mono Ico_subset_Icc_self)
    (fun t ht => (flux_before_hit_pos hμ hZ hHit ht).le)


/-- The preactivation flux of each shell from the second shell onward is
summable, without imposing signs: its first hit forces the needed sign on
the whole preceding interval. -/
theorem variableExposureHits_preactivation_flux {μ T : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (H : ℕ → ℝ) (hmono : Monotone H)
    (hw : Summable (fun i : ℕ => (Real.exp (H (i-1))*Z 0 i)^2))
    {N : ℕ} (hN : 2 ≤ N) (τ : ℕ → ℝ)
    (hpos : ∀ i, 0 < H (N+i))
    (hτ : ∀ i, VariableExposureHit H Z T (N+i) (τ i)) :
    let D := fun i => frozenTailEnergy μ (N+i+1) (Z (τ i)) -
      frozenTailEnergy μ (N+i+1) (Z 0)
    (∀ i, 0 ≤ D i) ∧ Summable D ∧
      (∑' i, D i) ≤ (1-μ)⁻¹ * ∑' i : ℕ, (Real.exp (H (N+i))*Z 0 (N+i+1))^2 := by
  refine preactivation_flux_summable hμ0 hμ1 hZ H hmono hw N τ
    (fun i => (hτ i).1) (fun i => (hτ i).2.1.le) ?_
  intro i s hs
  let j := N+i-2
  have hj : j+2 = N+i := by dsimp [j]; omega
  have hhit : VariableExposureHit (fun _ => H (N+i)) Z T (j+2) (τ i) := by
    rw [hj]
    exact hτ i
  have hh := flux_through_hit_nonneg hμ0 hZ (hpos i) hhit hs
  rw [hj] at hh
  exact neg_nonneg.mp hh

end Obukhov
