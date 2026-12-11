import Obukhov.Sharp

/-!
# The tail ahead of a site grows only while the site is negative

For `j ≥ 1` let `T_j(z) = Σ_{k ≥ j} μ^{k-j} z_k²` (the weights `tailWt` of
`Obukhov/Lyapunov.lean`). Along solutions `d/dt T_j = -2 Z_{j-1} Z_j²` (`tail_energy_deriv`).
Since `Z_j² ≤ T_j`, the right side is at most `2 (Z_{j-1})⁻ T_j`, where `x⁻ = max (-x) 0`.
Grönwall's inequality then gives bounds that hold for every solution, with no hypothesis on
the signs of the data.

* `tail_growth`: `T_j(Z(t)) ≤ T_j(Z(0)) · exp(2 ∫_0^t (Z_{j-1})⁻)`.
* `site_exposure_bound`: `Z_j(t)² ≤ T_j(Z(0)) · exp(2 ∫_0^t (Z_{j-1})⁻)`. A site can only grow
  through the time the site behind it spends negative, its *negative exposure*. At the flip of a
  tip `Z_{j-1}`, this bounds the new tip `Z_j` by the initial tail ahead of it and the whole
  negative exposure of the old tip (as fuel, as ignition site and as tip).
* `sum_tail_le`: `Σ_{j < N} T_j(z) ≤ ‖z‖²/(1 - μ)` for `0 ≤ μ < 1`.
* `norm_sq_le_of_exposure`: if `0 ≤ μ < 1` and every site has `∫_0^T (Z_j)⁻ ≤ C`, then
  `‖Z(t)‖² ≤ (1 + e^{2C}/(1 - μ)) ‖Z(0)‖²` on `[0,T]`. So the critical norm can become unbounded
  near a time `T` only if the negative exposures `∫_0^T (Z_j)⁻` are unbounded in `j`.
-/

open Set
open scoped InnerProductSpace

noncomputable section
namespace Obukhov

/-- The tail energy at `j` contains `z_j²` with weight `1`. -/
lemma sq_le_tail {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) (z : L2) :
    z j ^ 2 ≤ ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) z, z⟫_ℝ := by
  have h := finset_le_inner_wmul_self (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j)
    (tailWt_nonneg hμ0 j) z {j}
  rw [Finset.sum_singleton, tailWt_self, one_mul] at h
  exact h

/-- **Tail growth.** For any solution on `[0,T]` and `j ≥ 1`,
`T_j(Z(t)) ≤ T_j(Z(0)) exp(2 ∫_0^t (Z_{j-1})⁻)`. -/
theorem tail_growth {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) {j : ℕ} (hj : 1 ≤ j) :
    ∀ t ∈ Icc 0 T, ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) (Z t), Z t⟫_ℝ ≤
      ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) (Z 0), Z 0⟫_ℝ *
        Real.exp (2 * ∫ s in (0 : ℝ)..t, max (-(Z s (j - 1))) 0) := by
  set D := wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) with hD
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hT Z) := continuous_clampPath hT hZc
  have hcm : ∀ t ∈ Icc 0 T, clampPath hT Z t = Z t := fun t ht => clampPath_of_mem hT Z ht
  have h := le_mul_exp_integral_Icc
    (y := fun t => ⟪D (Z t), Z t⟫_ℝ)
    (y' := fun t => -2 * (Z t (j - 1) * Z t j ^ 2))
    (b := fun s => 2 * max (-(clampPath hT Z s (j - 1))) 0) (a := 0) (T := T)
    (continuous_const.mul ((continuous_coord_comp hc (j - 1)).neg.max continuous_const))
    ((D.continuous.comp_continuousOn hZc).inner hZc)
    (fun t ht => (tail_energy_deriv hμ0 hμ1 hZ hj t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      simp only [hcm t htc]
      have h1 := sq_le_tail hμ0 hμ1 j (Z t)
      have h2 : -(Z t (j - 1)) ≤ max (-(Z t (j - 1))) 0 := le_max_left _ _
      have h3 : 0 ≤ max (-(Z t (j - 1))) 0 := le_max_right _ _
      have h4 := sq_nonneg (Z t j)
      have h5 := mul_le_mul_of_nonneg_left h1 h3
      have h6 := mul_le_mul_of_nonneg_right h2 h4
      nlinarith [h5, h6])
  intro t ht
  have h' := h t ht
  have hI := integral_clampPath_of_mem hT Z (fun z => 2 * max (-(z (j - 1))) 0) ht
  simp only at hI
  rw [hI, intervalIntegral.integral_const_mul] at h'
  exact h'

/-- **A site grows only through the negative exposure of the site behind it.** For any
solution on `[0,T]` and `j ≥ 1`, `Z_j(t)² ≤ T_j(Z(0)) exp(2 ∫_0^t (Z_{j-1})⁻)`. -/
theorem site_exposure_bound {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) {j : ℕ} (hj : 1 ≤ j) :
    ∀ t ∈ Icc 0 T, Z t j ^ 2 ≤
      ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) (Z 0), Z 0⟫_ℝ *
        Real.exp (2 * ∫ s in (0 : ℝ)..t, max (-(Z s (j - 1))) 0) := fun t ht =>
  (sq_le_tail hμ0 hμ1 j (Z t)).trans (tail_growth hμ0 hμ1 hT hZ hj t ht)

lemma geom_sum_mul_one_sub (μ : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, μ ^ i) * (1 - μ) = 1 - μ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

lemma geom_sum_le_inv {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, μ ^ i ≤ 1 / (1 - μ) := by
  have h1 : 0 < 1 - μ := by linarith
  rw [le_div_iff₀ h1, geom_sum_mul_one_sub]
  have := pow_nonneg hμ0 n
  linarith

/-- The tail weights at a fixed site `k` sum to at most `1/(1 - μ)`. -/
lemma sum_tailWt_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (N k : ℕ) :
    ∑ j ∈ Finset.range N, tailWt μ j k ≤ 1 / (1 - μ) := by
  have h1 : ∑ j ∈ Finset.range N, tailWt μ j k ≤ ∑ j ∈ Finset.range (k + 1), tailWt μ j k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => j ≤ k)]
    have h2 : ∑ j ∈ (Finset.range N).filter (fun j => ¬ j ≤ k), tailWt μ j k = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        rw [Finset.mem_filter] at hj
        simp [tailWt, hj.2])
    rw [h2, add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      (fun j _ _ => tailWt_nonneg hμ0 j k)
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_range]
    omega
  have h3 : ∑ j ∈ Finset.range (k + 1), tailWt μ j k =
      ∑ j ∈ Finset.range (k + 1), μ ^ (k + 1 - 1 - j) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [tailWt, if_pos (by omega), show k + 1 - 1 - j = k - j by omega]
  have h4 := Finset.sum_range_reflect (fun i => μ ^ i) (k + 1)
  have h5 := geom_sum_le_inv hμ0 hμ1 (k + 1)
  calc ∑ j ∈ Finset.range N, tailWt μ j k ≤ ∑ j ∈ Finset.range (k + 1), tailWt μ j k := h1
    _ = ∑ j ∈ Finset.range (k + 1), μ ^ (k + 1 - 1 - j) := h3
    _ = ∑ j ∈ Finset.range (k + 1), μ ^ j := h4
    _ ≤ 1 / (1 - μ) := h5

/-- **The tail energies are summable in `j`.** For `0 ≤ μ < 1`,
`Σ_{j < N} T_j(z) ≤ ‖z‖²/(1 - μ)` for every `N`. -/
lemma sum_tail_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (z : L2) (N : ℕ) :
    ∑ j ∈ Finset.range N, ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1.le j) z, z⟫_ℝ ≤
      ‖z‖ ^ 2 / (1 - μ) := by
  simp only [inner_wmul]
  have hs : ∀ j ∈ Finset.range N, Summable (fun k => tailWt μ j k * z k * z k) := fun j _ =>
    summable_wsq _ (abs_tailWt_le hμ0 hμ1.le j) z z
  rw [← Summable.tsum_finsetSum hs]
  rw [norm_sq_eq_tsum, ← tsum_div_const]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum hs) ((summable_sq z).div_const _)
  have e : ∑ j ∈ Finset.range N, tailWt μ j k * z k * z k =
      (∑ j ∈ Finset.range N, tailWt μ j k) * z k ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [e]
  have h1 := sum_tailWt_le hμ0 hμ1 N k
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (z k))
  calc (∑ j ∈ Finset.range N, tailWt μ j k) * z k ^ 2 ≤ 1 / (1 - μ) * z k ^ 2 := h2
    _ = z k ^ 2 / (1 - μ) := by ring

/-- **A blow-up needs unbounded negative exposure.** Let `0 ≤ μ < 1` and let `Z` solve the
system on `[0,T]`. If `∫_0^T (Z_j)⁻ ≤ C` for every site `j`, then
`‖Z(t)‖² ≤ (1 + e^{2C}/(1 - μ)) ‖Z(0)‖²` for all `t ∈ [0,T]`. -/
theorem norm_sq_le_of_exposure {μ T C : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hT : 0 ≤ T)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hC : ∀ j, ∫ s in (0 : ℝ)..T, max (-(Z s j)) 0 ≤ C) :
    ∀ t ∈ Icc 0 T, ‖Z t‖ ^ 2 ≤ (1 + Real.exp (2 * C) / (1 - μ)) * ‖Z 0‖ ^ 2 := by
  intro t ht
  have hμ1' : μ ≤ 1 := hμ1.le
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  have h1μ : 0 < 1 - μ := by linarith
  have h1μ' : 1 - μ ≠ 0 := h1μ.ne'
  -- each site `j ≥ 1`
  have hsite : ∀ j, 1 ≤ j → Z t j ^ 2 ≤
      Real.exp (2 * C) * ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1' j) (Z 0), Z 0⟫_ℝ := by
    intro j hj
    have h := site_exposure_bound hμ0 hμ1' hT hZ hj t ht
    have hint : ∫ s in (0 : ℝ)..t, max (-(Z s (j - 1))) 0 ≤
        ∫ s in (0 : ℝ)..T, max (-(Z s (j - 1))) 0 := by
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall (fun s => le_max_right _ _)) ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hT]
      have hc : Continuous (clampPath hT Z) := continuous_clampPath hT hZc
      have hg : Continuous (fun s => max (-(clampPath hT Z s (j - 1))) 0) :=
        (continuous_coord_comp hc (j - 1)).neg.max continuous_const
      refine hg.continuousOn.congr (fun s hs => ?_)
      simp only [clampPath_of_mem hT Z hs]
    have hexp : Real.exp (2 * ∫ s in (0 : ℝ)..t, max (-(Z s (j - 1))) 0) ≤ Real.exp (2 * C) :=
      Real.exp_le_exp.2 (by linarith [hC (j - 1)])
    have hT0 : 0 ≤ ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1' j) (Z 0), Z 0⟫_ℝ :=
      (sq_nonneg _).trans (sq_le_tail hμ0 hμ1' j (Z 0))
    calc Z t j ^ 2 ≤ _ := h
      _ ≤ ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1' j) (Z 0), Z 0⟫_ℝ * Real.exp (2 * C) :=
        mul_le_mul_of_nonneg_left hexp hT0
      _ = _ := by ring
  -- site `0`
  have h0 : Z t 0 ^ 2 ≤ ‖Z 0‖ ^ 2 := by
    have := site_bound hμ0 hμ1' hT hZ t ht 0
    simpa [runLen] using this
  have hT0 : ∀ j, 0 ≤ ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1' j) (Z 0), Z 0⟫_ℝ := fun j =>
    (sq_nonneg _).trans (sq_le_tail hμ0 hμ1' j (Z 0))
  rw [norm_sq_eq_tsum]
  refine Real.tsum_le_of_sum_range_le (fun k => sq_nonneg _) (fun N => ?_)
  have hpos : 0 ≤ (1 + Real.exp (2 * C) / (1 - μ)) * ‖Z 0‖ ^ 2 := by
    have := div_nonneg (Real.exp_pos (2 * C)).le h1μ.le
    exact mul_nonneg (by linarith) (sq_nonneg _)
  rcases N with _ | N
  · simpa using hpos
  rw [Finset.sum_range_succ']
  have hsum : ∑ k ∈ Finset.range N, Z t (k + 1) ^ 2 ≤
      Real.exp (2 * C) * (‖Z 0‖ ^ 2 / (1 - μ)) := by
    calc ∑ k ∈ Finset.range N, Z t (k + 1) ^ 2
        ≤ ∑ k ∈ Finset.range N, Real.exp (2 * C) *
            ⟪wmul (tailWt μ (k + 1)) (abs_tailWt_le hμ0 hμ1' (k + 1)) (Z 0), Z 0⟫_ℝ :=
          Finset.sum_le_sum (fun k _ => hsite (k + 1) (by omega))
      _ = Real.exp (2 * C) * ∑ k ∈ Finset.range N,
            ⟪wmul (tailWt μ (k + 1)) (abs_tailWt_le hμ0 hμ1' (k + 1)) (Z 0), Z 0⟫_ℝ := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (2 * C) * ∑ k ∈ Finset.range (N + 1),
            ⟪wmul (tailWt μ k) (abs_tailWt_le hμ0 hμ1' k) (Z 0), Z 0⟫_ℝ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [Finset.sum_range_succ']
          linarith [hT0 0]
      _ ≤ Real.exp (2 * C) * (‖Z 0‖ ^ 2 / (1 - μ)) :=
          mul_le_mul_of_nonneg_left (sum_tail_le hμ0 hμ1 (Z 0) (N + 1)) (Real.exp_pos _).le
  have e : (1 + Real.exp (2 * C) / (1 - μ)) * ‖Z 0‖ ^ 2 =
      Real.exp (2 * C) * (‖Z 0‖ ^ 2 / (1 - μ)) + ‖Z 0‖ ^ 2 := by
    field_simp
    ring
  rw [e]
  linarith

end Obukhov
