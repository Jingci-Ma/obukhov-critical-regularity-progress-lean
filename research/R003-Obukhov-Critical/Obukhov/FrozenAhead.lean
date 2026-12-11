import Obukhov.WeightedMomentEndpoint

/-! The portion strictly ahead of a unit-exposure first-hit window remains
small in the full unweighted critical norm. -/

open Set
open scoped InnerProductSpace BigOperators

noncomputable section
namespace Obukhov

/-- Geometric tail energy normalized at the left shell. -/
def frozenTailEnergy (μ : ℝ) (j : ℕ) (z : L2) : ℝ :=
  ∑' n : ℕ, μ^n * (z (j+n))^2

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

/-- All-sign preheating bound: the physical energy can grow through its left
interface only by the integrated negative part of the left neighbour. -/
theorem frozenTailEnergy_le_exposure_closed {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (ht : 0 ≤ t)
    (hc' : ∀ s ∈ Icc 0 t, HasDerivWithinAt Z (F μ (Z s)) (Icc 0 t) s) (k : ℕ) :
    frozenTailEnergy μ (k+1) (Z t) ≤
      frozenTailEnergy μ (k+1) (Z 0) * Real.exp (2*negExposure Z k t) := by
  have hc : ContinuousOn Z (Icc 0 t) := fun s hs => (hc' s hs).continuousWithinAt
  have hclamp := continuous_clampPath ht hc
  let y := fun s => frozenTailEnergy μ (k+1) (Z s)
  let y' := fun s => -2*(Z s k*(Z s (k+1))^2)
  let b := fun s => 2*negPart (clampPath ht Z s) k
  have hbc : Continuous b := continuous_const.mul ((continuous_coord_comp hclamp k).neg.max
    continuous_const)
  have hy : ContinuousOn y (Icc 0 t) := by
    simp only [y, frozenTailEnergy_eq_inner hμ0 hμ1]
    exact ((wmul (tailWt μ (k+1)) (abs_tailWt_le hμ0 hμ1 (k+1))).continuous.comp_continuousOn hc).inner hc
  have hy' : ∀ s ∈ Ico 0 t, HasDerivWithinAt y (y' s) (Ici s) s := by
    intro s hs
    have hh := tail_energy_deriv hμ0 hμ1 hc' (j := k+1) (by omega)
      s (Ico_subset_Icc_self hs)
    rw [Nat.add_sub_cancel] at hh
    convert hh.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs) using 1
    exact funext fun x => frozenTailEnergy_eq_inner hμ0 hμ1 (k+1) (Z x)
  have hver : ∀ s ∈ Ico 0 t, y' s ≤ b s * y s := by
    intro s hs
    simp only [b, clampPath_of_mem ht Z (Ico_subset_Icc_self hs)]
    have hx : -(Z s k) ≤ negPart (Z s) k := le_max_left _ _
    have hx0 : 0 ≤ negPart (Z s) k := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg (Z s (k+1)))
    have h2 := mul_le_mul_of_nonneg_left (frozenTailEnergy_coord_le hμ0 hμ1 (k+1) (Z s)) hx0
    dsimp [y,y']
    linarith only [h1,h2]
  have h := le_mul_exp_integral hbc hy hy' hver t ⟨ht,le_rfl⟩
  have hb : (∫ s in (0 : ℝ)..t, b s) = 2*negExposure Z k t := by
    unfold b negExposure
    rw [intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    change negPart (clampPath ht Z s) k = _
    rw [clampPath_of_mem ht Z hs]
  simpa only [hb, y] using h


/-- Proper-time version of the closed-interval forward exposure estimate. -/
theorem frozenTailEnergy_le_exposure {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {t : ℝ} (ht : t ∈ Ico 0 T) (k : ℕ) :
    frozenTailEnergy μ (k+1) (Z t) ≤
      frozenTailEnergy μ (k+1) (Z 0) * Real.exp (2*negExposure Z k t) :=
  frozenTailEnergy_le_exposure_closed hμ0 hμ1 ht.1
    (fun s hs => (hZ s ⟨hs.1,hs.2.trans_lt ht.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt ht.2⟩)) k

/-- Normalized geometric tail energy is bounded by the critical tail norm squared. -/
theorem frozenTailEnergy_le_critical_tail {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : frozenTailEnergy μ j z ≤ ∑' n : ℕ, (z (j+n))^2 := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  refine (frozenTailTerms_summable hμ0 hμ1 j z).tsum_le_tsum (fun n => ?_) hs
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ0 hμ1) (sq_nonneg _)).trans_eq (one_mul _)

/-- Before its predecessor's unit exposure, a shell is bounded by its own initial
physical tail energy, with no assumptions on signs. -/
theorem frozen_coord_of_predecessor_exposure_le_one {μ T : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {t : ℝ} (ht : t ∈ Ico 0 T) (k : ℕ)
    (hA : negExposure Z k t ≤ 1) :
    (Z t (k+1))^2 ≤ Real.exp 2 * frozenTailEnergy μ (k+1) (Z 0) := by
  have h := (frozenTailEnergy_coord_le hμ0 hμ1 (k+1) (Z t)).trans
    (frozenTailEnergy_le_exposure hμ0 hμ1 hZ ht k)
  have hExp : Real.exp (2*negExposure Z k t) ≤ Real.exp 2 := by
    apply Real.exp_le_exp.mpr
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left hExp
    (frozenTailEnergy_nonneg hμ0 (k+1) (Z 0))).trans_eq (mul_comm _ _))

/-- The entire region two or more shells ahead of the first-hit frontier has
small individual shell magnitudes, including at the window endpoints. -/
theorem firstExposureHits_frozen_coord {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {N : ℕ} {τ : ℕ → ℝ}
    (hfirst : ∀ n, FirstExposureHit Z T (N+n) (τ n)) (hstep : StrictMono τ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (τ n) (τ (n+1))) (i : ℕ) (hi : N+n+2 ≤ i) :
    (Z t i)^2 ≤ Real.exp 2 * frozenTailEnergy μ i (Z 0) := by
  let m := i-1-N
  have hm : N+m = i-1 := by dsimp [m]; omega
  have hm' : n+1 ≤ m := by dsimp [m]; omega
  have htτ := ht.2.trans (hstep.monotone hm')
  have ht0 := (hfirst n).1.1.trans ht.1
  have htT := ht.2.trans_lt (hfirst (n+1)).1.2
  have hA : negExposure Z (i-1) t ≤ 1 := by
    rw [← hm]
    rcases htτ.lt_or_eq with hl | he
    · exact ((hfirst m).2.2 t ⟨ht0,hl⟩).le
    · rw [he, (hfirst m).2.1]
  have h := frozen_coord_of_predecessor_exposure_le_one hμ0 hμ1 hZ ⟨ht0,htT⟩ (i-1) hA
  rwa [show i-1+1=i by omega] at h

end Obukhov
