import Obukhov.Exposure

/-!
# Blocked tips: the older-wake term cannot be dropped

Stage 6 (`tip_exposure`) bounds the exposure of a tip phase by
`√μ ∫ |Z_{k+1}| ≤ π/2 + ½ ∫ (Z_{k-1})⁺`. This file shows that the older-wake term is needed:
a large older wake can keep the wake small, so the tip is not damped, and its exposure (hence
the ignition factor `exp ∫ |Z_{k+1}|` of the site ahead) is unbounded. What survives is the
energy cap, which applies from any intermediate time.

Main results.
* `tail_zero`: if the datum vanishes from a site `j ≥ 1` on, so does the solution.
* `blocked_tip`: for the datum `D e₀ - v₀ e₂` (older wake `D` at site 0, empty wake, tip `-v₀`),
  every solution on `[0,T]` keeps `Z₁ ≥ 0 > Z₂` and
  `√μ ∫₀ᵀ |Z₂| ≥ D/(√μ v₀) · (1 - exp(-μ v₀² T / D))`.
* `exposure_unbounded`: tip phases (wake `≥ 0`, tip `< 0` on `[0,T]`) of solutions in `ℓ²` can
  have arbitrarily large exposure `√μ ∫ |Z₂|`.
* `wake_le`: while the site behind `Z_m` is at least `q > 0`, the wake `Z_m ≥ 0` stays below
  `Z_m(a) e^{-q(t-a)} + μ V²/q` (`V` bounds the tip): a blocked step leaves a small wake.
* `step_cap`: during a tip phase, for every intermediate time `t`,
  `μ Z_{k+2}(b)² ≤ Z_{k+1}(t)² + μ (Z_{k+2}(a) exp ∫ₐᵗ |Z_{k+1}|)²`.
-/

open Set
open scoped Real InnerProductSpace

noncomputable section
namespace Obukhov

@[simp] lemma prev_one (z : ℕ → ℝ) : prev z 1 = z 0 := rfl
@[simp] lemma prev_two (z : ℕ → ℝ) : prev z 2 = z 1 := rfl

/-! ### Zero tails stay zero -/

lemma tailWt_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (j k : ℕ) : 0 ≤ tailWt μ j k := by
  unfold tailWt
  split_ifs
  · exact pow_nonneg hμ0 _
  · exact le_rfl

lemma tailWt_self (μ : ℝ) (j : ℕ) : tailWt μ j j = 1 := by
  simp [tailWt]

/-- **Zero tails stay zero.** If the datum vanishes from the site `j ≥ 1` on, so does every
solution on `[0,T]` (`μ > 0`). Proof: the tail energy `T_j` satisfies `T_j' = -2 Z_{j-1} Z_j²
≤ 2 M T_j` and `T_j(0) = 0`. -/
theorem tail_zero {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) {j : ℕ} (hj : 1 ≤ j)
    (h0 : ∀ k, j ≤ k → Z 0 k = 0) :
    ∀ t ∈ Icc 0 T, ∀ k, j ≤ k → Z t k = 0 := by
  set D := wmul (tailWt μ j) (abs_tailWt_le hμ.le hμ1 j) with hD
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  set M := max B 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hT0 : ⟪D (Z 0), Z 0⟫_ℝ = 0 := by
    rw [hD, inner_wmul]
    have e : ∀ k, tailWt μ j k * Z 0 k * Z 0 k = 0 := by
      intro k
      by_cases hk : j ≤ k
      · rw [h0 k hk]; ring
      · simp [tailWt, hk]
    simp [e]
  have hle : ∀ t ∈ Icc 0 T, Z t j ^ 2 ≤ ⟪D (Z t), Z t⟫_ℝ := by
    intro t _
    have := finset_le_inner_wmul_self (tailWt μ j) (abs_tailWt_le hμ.le hμ1 j)
      (tailWt_nonneg hμ.le j) (Z t) {j}
    simpa [tailWt_self] using this
  have h := le_mul_exp (y := fun t => ⟪D (Z t), Z t⟫_ℝ)
    (y' := fun t => -2 * (Z t (j - 1) * Z t j ^ 2)) (T := T) (c := 2 * M)
    ((D.continuous.comp_continuousOn hZc).inner hZc)
    (fun t ht => (tail_energy_deriv hμ.le hμ1 hZ hj t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have h1 : |Z t (j - 1)| ≤ M :=
        (abs_apply_le (Z t) (j - 1)).trans ((hB t htc).trans (le_max_left _ _))
      have h2 := hle t htc
      have h3 : -(Z t (j - 1)) ≤ M := (neg_le_abs _).trans h1
      have h4 : 0 ≤ Z t j ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h3 h4, mul_le_mul_of_nonneg_left h2 hM0])
  intro t ht k hk
  have ht' := h t ht
  dsimp only at ht'
  rw [hT0, zero_mul] at ht'
  have hterm := finset_le_inner_wmul_self (tailWt μ j) (abs_tailWt_le hμ.le hμ1 j)
    (tailWt_nonneg hμ.le j) (Z t) {k}
  simp only [Finset.sum_singleton] at hterm
  have hw : 0 < tailWt μ j k := by
    unfold tailWt; rw [if_pos hk]; exact pow_pos hμ _
  have hk0 : tailWt μ j k * Z t k ^ 2 ≤ 0 := hterm.trans ht'
  have hsq : Z t k ^ 2 ≤ 0 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos hw hc]
  exact (pow_eq_zero_iff (two_ne_zero)).1 (le_antisymm hsq (sq_nonneg _))

/-! ### The blocked tip -/

/-- The third unit vector of `ℓ²`. -/
def e2 : L2 := lp.single 2 2 (1 : ℝ)

/-- The blocked datum: older wake `D` at site 0, empty wake at site 1, tip `-v₀` at site 2. -/
def blockedDatum (D v0 : ℝ) : L2 := D • e0 - v0 • e2

lemma blockedDatum_apply (D v0 : ℝ) (j : ℕ) :
    blockedDatum D v0 j = (if j = 0 then D else 0) - (if j = 2 then v0 else 0) := by
  simp [blockedDatum, e0, e2, lp.single_apply, Pi.single_apply]

/-- **A blocked tip has unbounded exposure.** Every solution on `[0,T]` from the datum
`D e₀ - v₀ e₂` (`D, v₀ > 0`) is in a tip phase of site 2 throughout (`Z₁ ≥ 0 > Z₂`), and
`√μ ∫₀ᵀ |Z₂| ≥ D/(√μ v₀) · (1 - exp(-(μ v₀²/D) T))`. The site 0 has no left neighbour, so the older
wake never decays (`Z₀ ≥ D`); it keeps the wake below `μ v₀²/D`, and the tip decays at most
like `exp(-(μ v₀²/D) t)`. -/
theorem blocked_tip {μ D v0 T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hD : 0 < D) (hv0 : 0 < v0)
    (hT : 0 ≤ T) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (h0 : Z 0 = blockedDatum D v0) :
    (∀ t ∈ Icc 0 T, 0 ≤ Z t 1) ∧ (∀ t ∈ Icc 0 T, Z t 2 < 0) ∧
      D / (Real.sqrt μ * v0) * (1 - Real.exp (-(μ * v0 ^ 2 / D * T))) ≤
        Real.sqrt μ * ∫ t in (0 : ℝ)..T, -(Z t 2) := by
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hT Z) := continuous_clampPath hT hZc
  have hcm : ∀ t ∈ Icc 0 T, clampPath hT Z t = Z t := fun t ht => clampPath_of_mem hT Z ht
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (F μ (Z t)) (Ici t) t := fun t ht =>
    (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hcoord : ∀ k, ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => Z s k) (F μ (Z t) k) (Ici t) t :=
    fun k t ht => hasDerivWithinAt_coord (hd t ht) k
  have hcont : ∀ k, ContinuousOn (fun s => Z s k) (Icc 0 T) := fun k =>
    (coord k).continuous.comp_continuousOn hZc
  have hd0 : Z 0 0 = D := by rw [h0, blockedDatum_apply]; simp
  have hd1 : Z 0 1 = 0 := by rw [h0, blockedDatum_apply]; simp
  have hd2 : Z 0 2 = -v0 := by rw [h0, blockedDatum_apply]; simp
  -- sites `≥ 3` stay zero
  have h3 : ∀ t ∈ Icc 0 T, Z t 3 = 0 := by
    have := tail_zero hμ hμ1 hZ (j := 3) (by norm_num) (fun k hk => by
      rw [h0, blockedDatum_apply, if_neg (by omega), if_neg (by omega)]; ring)
    exact fun t ht => this t ht 3 le_rfl
  -- the older wake never decays
  have hZ0 : ∀ t ∈ Icc 0 T, D ≤ Z t 0 := by
    have h := le_mul_exp (y := fun t => -(Z t 0)) (y' := fun t => -(F μ (Z t) 0)) (T := T)
      (c := 0) (hcont 0).neg (fun t ht => (hcoord 0 t ht).neg)
      (fun t ht => by
        simp only [F_apply, prev_zero, zero_mul, sub_zero]
        nlinarith [mul_nonneg hμ.le (sq_nonneg (Z t 1))])
    intro t ht
    have := h t ht
    simp only [zero_mul, Real.exp_zero, mul_one, hd0] at this
    linarith
  -- the wake stays nonnegative
  have hZ1 : ∀ t ∈ Icc 0 T, 0 ≤ Z t 1 := by
    have h := le_mul_exp_integral (y := fun t => -(Z t 1)) (y' := fun t => -(F μ (Z t) 1))
      (b := fun t => -(clampPath hT Z t 0)) (T := T)
      (continuous_coord_comp hc 0).neg (hcont 1).neg (fun t ht => (hcoord 1 t ht).neg)
      (fun t ht => by
        simp only [F_apply, prev_one, hcm t (Ico_subset_Icc_self ht)]
        nlinarith [mul_nonneg hμ.le (sq_nonneg (Z t 2))])
    intro t ht
    have := h t ht
    simp only [hd1, neg_zero, zero_mul] at this
    linarith
  -- the tip: `-v₀ exp(∫ -Z₁) ` from both sides
  set B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, -(clampPath hT Z s 1) with hBdef
  have htip : ∀ t ∈ Icc 0 T, Z t 2 ≤ -v0 * Real.exp (B t) ∧ -(Z t 2) ≤ v0 * Real.exp (B t) := by
    have hlin : ∀ t ∈ Ico 0 T, F μ (Z t) 2 = -(clampPath hT Z t 1) * Z t 2 := by
      intro t ht
      simp only [F_apply, prev_two, hcm t (Ico_subset_Icc_self ht)]
      rw [show (2 : ℕ) + 1 = 3 by rfl, h3 t (Ico_subset_Icc_self ht)]
      ring
    have hup := le_mul_exp_integral (y := fun t => Z t 2) (y' := fun t => F μ (Z t) 2)
      (b := fun t => -(clampPath hT Z t 1)) (T := T)
      (continuous_coord_comp hc 1).neg (hcont 2) (fun t ht => hcoord 2 t ht)
      (fun t ht => by dsimp only; rw [hlin t ht])
    have hlo := le_mul_exp_integral (y := fun t => -(Z t 2)) (y' := fun t => -(F μ (Z t) 2))
      (b := fun t => -(clampPath hT Z t 1)) (T := T)
      (continuous_coord_comp hc 1).neg (hcont 2).neg (fun t ht => (hcoord 2 t ht).neg)
      (fun t ht => by dsimp only; rw [hlin t ht]; ring_nf; exact le_rfl)
    intro t ht
    have e1 := hup t ht
    have e2 := hlo t ht
    simp only [hd2] at e1 e2
    exact ⟨by simpa [hBdef] using e1, by simpa [hBdef] using e2⟩
  have hB0 : ∀ t ∈ Icc 0 T, B t ≤ 0 := by
    intro t ht
    simp only [hBdef, intervalIntegral.integral_neg, neg_nonpos]
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hcm s hs']
    exact hZ1 s hs'
  have hv : ∀ t ∈ Icc 0 T, 0 < -(Z t 2) ∧ -(Z t 2) ≤ v0 := by
    intro t ht
    obtain ⟨e1, e2⟩ := htip t ht
    have hE := Real.exp_pos (B t)
    have hE1 : Real.exp (B t) ≤ 1 := Real.exp_le_one_iff.2 (hB0 t ht)
    constructor
    · nlinarith [mul_pos hv0 hE]
    · nlinarith
  -- the wake stays below `μ v₀²/D`
  set c := μ * v0 ^ 2 / D with hcdef
  have hc0 : 0 < c := by positivity
  have hZ1up : ∀ t ∈ Icc 0 T, Z t 1 ≤ c := by
    have h := le_mul_exp (y := fun t => Z t 1 - c) (y' := fun t => F μ (Z t) 1) (T := T)
      (c := -D) ((hcont 1).sub continuousOn_const) (fun t ht => (hcoord 1 t ht).sub_const c)
      (fun t ht => by
        have htc := Ico_subset_Icc_self ht
        simp only [F_apply, prev_one]
        have h1 := hZ0 t htc
        have h2 := hZ1 t htc
        obtain ⟨h3, h4⟩ := hv t htc
        have h5 : Z t 2 ^ 2 ≤ v0 ^ 2 := by nlinarith
        have h6 : D * Z t 1 ≤ Z t 0 * Z t 1 := mul_le_mul_of_nonneg_right h1 h2
        have h7 : -D * (Z t 1 - c) = -(D * Z t 1) + μ * v0 ^ 2 := by
          rw [hcdef]; field_simp; ring
        rw [h7]
        nlinarith [mul_le_mul_of_nonneg_left h5 hμ.le])
    intro t ht
    have := h t ht
    simp only [hd1, zero_sub] at this
    have hE := Real.exp_pos (-D * t)
    nlinarith [mul_pos hc0 hE]
  -- hence `|Z₂(t)| ≥ v₀ exp(-c t)`
  have hlow : ∀ t ∈ Icc 0 T, v0 * Real.exp (-(c * t)) ≤ -(Z t 2) := by
    intro t ht
    have hBt : -(c * t) ≤ B t := by
      have hI := integral_le_mul ht.1 (continuous_coord_comp hc 1) (C := c) (fun s hs => by
        have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [hcm s hs']
        exact hZ1up s hs')
      have e : B t = -∫ s in (0 : ℝ)..t, clampPath hT Z s 1 := by
        simp only [hBdef, intervalIntegral.integral_neg]
      rw [e]
      linarith
    have := (htip t ht).1
    have hmono := Real.exp_le_exp.2 hBt
    nlinarith [mul_le_mul_of_nonneg_left hmono hv0.le]
  refine ⟨hZ1, fun t ht => by linarith [(hv t ht).1], ?_⟩
  -- integrate the lower bound
  have hint : ∫ t in (0 : ℝ)..T, v0 * Real.exp (-(c * t)) = v0 / c * (1 - Real.exp (-(c * T))) := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t => -(v0 / c) * Real.exp (-(c * t)))
        (v0 * Real.exp (-(c * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t => -(c * t)) (-c) x := by
        simpa using ((hasDerivAt_id x).const_mul c).neg
      have h2 := (h1.exp).const_mul (-(v0 / c))
      convert h2 using 1
      field_simp
    have hcI : IntervalIntegrable (fun t => v0 * Real.exp (-(c * t))) MeasureTheory.volume 0 T :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
        |>.intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcI]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring
  have hmono : ∫ t in (0 : ℝ)..T, v0 * Real.exp (-(c * t)) ≤ ∫ t in (0 : ℝ)..T, -(Z t 2) := by
    apply intervalIntegral.integral_mono_on hT
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 T
    · exact ((hcont 2).neg).intervalIntegrable_of_Icc hT
    · exact hlow
  rw [hint] at hmono
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have e : D / (Real.sqrt μ * v0) = Real.sqrt μ * (v0 / c) := by
    rw [hcdef]; field_simp; rw [hs2]
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono hs.le

/-- **No a priori bound on the exposure of a tip phase.** For `0 < μ ≤ 1` and every `M` there are
an `ℓ²` solution and a time `T` such that on `[0,T]` the wake `Z₁` is nonnegative, the tip `Z₂`
negative, and `√μ ∫₀ᵀ |Z₂| ≥ M`. So the older-wake term in `tip_exposure` cannot be dropped. -/
theorem exposure_unbounded {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (M : ℝ) :
    ∃ (Z : ℝ → L2) (T : ℝ), 0 ≤ T ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ Z t 1) ∧ (∀ t ∈ Icc 0 T, Z t 2 < 0) ∧
      M ≤ Real.sqrt μ * ∫ t in (0 : ℝ)..T, -(Z t 2) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  set M' := max M 1 with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set D := 2 * Real.sqrt μ * M' with hDdef
  have hD : 0 < D := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T := D * Real.log 2 / μ with hTdef
  have hT : 0 ≤ T := by positivity
  have hrun : NegRunBound (blockedDatum D 1) 1 := isolated_runBound (fun k hk => by
    rw [blockedDatum_apply] at hk ⊢
    by_cases h : k = 1
    · subst h; norm_num
    · exfalso
      rw [if_neg (by omega), if_neg (by omega)] at hk
      norm_num at hk)
  obtain ⟨Z, hZ0, hZ, -⟩ := global_existence hμ.le hμ1 (blockedDatum D 1) hrun hT
  obtain ⟨h1, h2, h3⟩ := blocked_tip hμ hμ1 hD one_pos hT hZ hZ0
  refine ⟨Z, T, hT, hZ, h1, h2, le_trans ?_ h3⟩
  have e1 : μ * 1 ^ 2 / D * T = Real.log 2 := by
    rw [hTdef]; field_simp
  have e2 : D / (Real.sqrt μ * 1) = 2 * M' := by
    rw [hDdef]; field_simp
  rw [e1, e2, Real.exp_neg, Real.exp_log (by norm_num)]
  have : M ≤ M' := le_max_left _ _
  norm_num
  linarith

/-! ### A blocked step leaves a small wake -/

/-- **Wake suppression.** While the site behind `Z_m` is at least `q > 0`, `Z_m ≥ 0` and
`Z_{m+1}² ≤ V²`, the site `Z_m` stays below `Z_m(a) e^{-q(t-a)} + μ V²/q`. In a blocked tip
phase (`m` = the wake, `q` a lower bound for the older wake, `V` a bound for the tip) this says
the wake handed to the next step is at most of order `μ V²/q`. -/
theorem wake_le {μ a b q V : ℝ} (hμ : 0 ≤ μ) (hq : 0 < q) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {m : ℕ}
    (hD : ∀ t ∈ Icc a b, q ≤ prev (Z t) m) (hP : ∀ t ∈ Icc a b, 0 ≤ Z t m)
    (hV : ∀ t ∈ Icc a b, Z t (m + 1) ^ 2 ≤ V ^ 2) :
    ∀ t ∈ Icc a b, Z t m ≤ Z a m * Real.exp (-(q * (t - a))) + μ * V ^ 2 / q := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have h := le_mul_exp_integral_Icc (y := fun t => Z t m - μ * V ^ 2 / q)
    (y' := fun t => F μ (Z t) m) (b := fun _ => -q) (a := a) (T := b) continuous_const
    (((coord m).continuous.comp_continuousOn hZc).sub continuousOn_const)
    (fun t ht => ((hasDerivWithinAt_coord (hZ t (Ico_subset_Icc_self ht)) m).sub_const _
      ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have h1 := hD t htc
      have h2 := hP t htc
      have h3 := hV t htc
      simp only [F_apply]
      have h4 : q * Z t m ≤ prev (Z t) m * Z t m := mul_le_mul_of_nonneg_right h1 h2
      have h5 : μ * Z t (m + 1) ^ 2 ≤ μ * V ^ 2 := mul_le_mul_of_nonneg_left h3 hμ
      have e : -q * (Z t m - μ * V ^ 2 / q) = -(q * Z t m) + μ * V ^ 2 := by
        field_simp
        ring
      rw [e]
      linarith)
  intro t ht
  have h' := h t ht
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h'
  have e2 : (t - a) * -q = -(q * (t - a)) := by ring
  rw [e2] at h'
  have h5 : 0 ≤ μ * V ^ 2 / q * Real.exp (-(q * (t - a))) := by positivity
  nlinarith [h5]

/-! ### The energy cap from an intermediate time -/

/-- **Energy cap from any intermediate time.** During a tip phase on `[a,b]` (wake `Z_k ≥ 0`)
with `Z_{k+2} ≤ 0`, for every `t ∈ [a,b]`:
`μ Z_{k+2}(b)² ≤ Z_{k+1}(t)² + μ (Z_{k+2}(a) exp ∫ₐᵗ |Z_{k+1}|)²`.
So the new tip is bounded by what is left of the old tip at time `t` plus what the ignition site
has gained by then. `t = a` gives the energy cap `pair_energy`, `t = b` the ignition bound. -/
theorem step_cap {μ a b : ℝ} (hμ : 0 ≤ μ) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {k : ℕ}
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t k) (hu : ∀ t ∈ Icc a b, Z t (k + 2) ≤ 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    μ * Z b (k + 2) ^ 2 ≤ Z t (k + 1) ^ 2 +
      μ * (Z a (k + 2) * Real.exp (∫ s in a..t, -(Z s (k + 1)))) ^ 2 := by
  have hZ1 : ∀ s ∈ Icc a t, HasDerivWithinAt Z (F μ (Z s)) (Icc a t) s := fun s hs =>
    (hZ s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)
  have hZ2 : ∀ s ∈ Icc t b, HasDerivWithinAt Z (F μ (Z s)) (Icc t b) s := fun s hs =>
    (hZ s ⟨ht.1.trans hs.1, hs.2⟩).mono (Icc_subset_Icc_left ht.1)
  have e1 := pair_energy ht.2 hZ2 (k := k) (fun s hs => hP s ⟨ht.1.trans hs.1, hs.2⟩)
    (fun s hs => hu s ⟨ht.1.trans hs.1, hs.2⟩)
  have e2 := ahead_le hμ ht.1 hZ1 k
  set X := ∫ s in a..t, -(Z s (k + 1)) with hX
  have h0 : 0 ≤ -(Z t (k + 2)) := by linarith [hu t ht]
  have hsq : Z t (k + 2) ^ 2 ≤ (Z a (k + 2) * Real.exp X) ^ 2 := by
    have r1 : Z t (k + 2) ^ 2 = (-(Z t (k + 2))) ^ 2 := by ring
    have r2 : (Z a (k + 2) * Real.exp X) ^ 2 = (-(Z a (k + 2)) * Real.exp X) ^ 2 := by ring
    rw [r1, r2]
    exact pow_le_pow_left₀ h0 e2 2
  nlinarith [mul_le_mul_of_nonneg_left hsq hμ, sq_nonneg (Z b (k + 1))]

/-! ### The older wake drains backward like a front -/

/-- Algebraic heart of the backward (older-wake) angle estimate. -/
lemma older_angle_alg {s μ Q D P R : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = μ) (hQ : 0 ≤ Q) (hD : 0 < D) :
    s * D - max R 0 / 2 - μ / 2 * (P ^ 2 / D) - 1 / (1 + (Q / (s * D)) ^ 2) *
      (((μ * D ^ 2 - R * Q) * (s * D) - Q * (s * (μ * P ^ 2 - Q * D))) / (s * D) ^ 2) ≤ 0 := by
  subst hs2
  have hsD : 0 < s * D := mul_pos hs hD
  have hN : 0 < s ^ 2 * D ^ 2 + Q ^ 2 := by positivity
  set L := P ^ 2 / D with hL
  have hL0 : 0 ≤ L := by positivity
  have hP : P ^ 2 = L * D := by rw [hL]; field_simp
  have e : 1 / (1 + (Q / (s * D)) ^ 2) *
      (((s ^ 2 * D ^ 2 - R * Q) * (s * D) - Q * (s * (s ^ 2 * P ^ 2 - Q * D))) / (s * D) ^ 2)
      = (s * D * (s ^ 2 * D ^ 2 + Q ^ 2) - s * R * Q * D - s ^ 3 * Q * P ^ 2)
          / (s ^ 2 * D ^ 2 + Q ^ 2) := by
    field_simp
    ring
  rw [e, sub_nonpos, le_div_iff₀ hN, hP]
  have h1 : 0 ≤ (max R 0 - R) * (s * Q * D) :=
    mul_nonneg (sub_nonneg.2 (le_max_left _ _)) (by positivity)
  have h2 : 0 ≤ max R 0 * (s * D - Q) ^ 2 := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have h3 : 0 ≤ L * (s * D - Q) ^ 2 := mul_nonneg hL0 (sq_nonneg _)
  nlinarith [h1, h2, h3, mul_nonneg (mul_nonneg hs.le hs.le) h3]

/-- **Backward angle.** Scalar form: `Q ≥ 0` the site behind the older wake, `D > 0` the older
wake, `P` the site ahead of it (the wake of the tip), `R` the site two behind; `Y' = D`,
`W' = R⁺`, `Lk' = P²/D`. No flip is needed: the angle `arctan(Q/(√μ D))` stays below `π/2`. -/
theorem older_angle {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {Q D P R Y W Lk : ℝ → ℝ}
    (hQc : ContinuousOn Q (Icc a b)) (hDc : ContinuousOn D (Icc a b))
    (hYc : ContinuousOn Y (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hLc : ContinuousOn Lk (Icc a b))
    (hQ' : ∀ t ∈ Ico a b, HasDerivWithinAt Q (μ * D t ^ 2 - R t * Q t) (Ici t) t)
    (hD' : ∀ t ∈ Ico a b, HasDerivWithinAt D (μ * P t ^ 2 - Q t * D t) (Ici t) t)
    (hY' : ∀ t ∈ Ico a b, HasDerivWithinAt Y (D t) (Ici t) t)
    (hW' : ∀ t ∈ Ico a b, HasDerivWithinAt W (max (R t) 0) (Ici t) t)
    (hL' : ∀ t ∈ Ico a b, HasDerivWithinAt Lk (P t ^ 2 / D t) (Ici t) t)
    (hQ0 : ∀ t ∈ Icc a b, 0 ≤ Q t) (hD0 : ∀ t ∈ Icc a b, 0 < D t) :
    Real.sqrt μ * (Y b - Y a) ≤ π / 2 - Real.arctan (Q a / (Real.sqrt μ * D a))
      + (W b - W a) / 2 + μ / 2 * (Lk b - Lk a) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  set s := Real.sqrt μ with hs_def
  set h : ℝ → ℝ := fun t => s * Y t - W t / 2 - μ / 2 * Lk t
    - Real.arctan (Q t / (s * D t)) with hh_def
  have hψc : ContinuousOn (fun t => Real.arctan (Q t / (s * D t))) (Icc a b) := by
    have : ContinuousOn (fun t => Q t / (s * D t)) (Icc a b) :=
      hQc.div (continuousOn_const.mul hDc) (fun t ht => (mul_pos hs (hD0 t ht)).ne')
    exact Real.continuous_arctan.comp_continuousOn this
  have hhc : ContinuousOn h (Icc a b) :=
    (((continuousOn_const.mul hYc).sub (hWc.div_const 2)).sub
      (continuousOn_const.mul hLc)).sub hψc
  have hh' : ∀ t ∈ Ico a b, HasDerivWithinAt h
      (s * D t - max (R t) 0 / 2 - μ / 2 * (P t ^ 2 / D t) - 1 / (1 + (Q t / (s * D t)) ^ 2) *
        (((μ * D t ^ 2 - R t * Q t) * (s * D t) - Q t * (s * (μ * P t ^ 2 - Q t * D t)))
          / (s * D t) ^ 2)) (Ici t) t := by
    intro t ht
    have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hq := (hD' t ht).const_mul s
    have hρ := (hQ' t ht).div hq (mul_pos hs (hD0 t htc)).ne'
    have hψ' := (Real.hasDerivAt_arctan (Q t / (s * D t))).comp_hasDerivWithinAt t hρ
    exact ((((hY' t ht).const_mul s).sub ((hW' t ht).div_const 2)).sub
      ((hL' t ht).const_mul (μ / 2))).sub hψ'
  have key := image_le_of_deriv_right_le_deriv_boundary hhc hh'
    (B := fun _ => h a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
      exact older_angle_alg hs hs2 (hQ0 t htc) (hD0 t htc))
  have hb := key (right_mem_Icc.2 hab)
  have hlt := Real.arctan_lt_pi_div_two (Q b / (s * D b))
  simp only [hh_def] at hb
  linarith

/-- **The older wake drains backward like a front.** While `Z_k ≥ 0` and `Z_{k+1} > 0`,
`√μ ∫ Z_{k+1} ≤ π/2 + ½ ∫ (Z_{k-1})⁺ + (μ/2) ∫ Z_{k+2}²/Z_{k+1}`.
Read with `Z_{k+1}` the older wake of a tip at `k+3`: the older-wake integral of `tip_exposure`
is at most `π/(2√μ)` plus two corrections, a large site two behind the older wake (which shields
it) and refilling from the wake ahead. The bound needs a site behind the older wake, which is
why the boundary site 0 can block for ever (`blocked_tip`). -/
theorem older_exposure {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {k : ℕ}
    (hQ : ∀ t ∈ Icc a b, 0 ≤ Z t k) (hD : ∀ t ∈ Icc a b, 0 < Z t (k + 1)) :
    Real.sqrt μ * ∫ t in a..b, Z t (k + 1) ≤
      π / 2 + (∫ t in a..b, max (prev (Z t) k) 0) / 2
        + μ / 2 * ∫ t in a..b, Z t (k + 2) ^ 2 / Z t (k + 1) := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have hcm : ∀ t ∈ Icc a b, clampPath hab Z t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have hpos : ∀ t, 0 < clampPath hab Z t (k + 1) := fun t => hD _ (projIcc a b hab t).2
  have g1 : Continuous (fun t => clampPath hab Z t (k + 1)) := continuous_coord_comp hc (k + 1)
  have g2 : Continuous (fun t => max (prev (clampPath hab Z t) k) 0) :=
    (continuous_prev_comp hc k).max continuous_const
  have g3 : Continuous (fun t => clampPath hab Z t (k + 2) ^ 2 / clampPath hab Z t (k + 1)) :=
    ((continuous_coord_comp hc (k + 2)).pow 2).div g1 (fun t => (hpos t).ne')
  have hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt Z (F μ (Z t)) (Ici t) t := fun t ht =>
    (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have main := older_angle hμ hab (Q := fun t => Z t k) (D := fun t => Z t (k + 1))
    (P := fun t => Z t (k + 2)) (R := fun t => prev (Z t) k)
    (Y := fun r => ∫ t in a..r, clampPath hab Z t (k + 1))
    (W := fun r => ∫ t in a..r, max (prev (clampPath hab Z t) k) 0)
    (Lk := fun r => ∫ t in a..r, clampPath hab Z t (k + 2) ^ 2 / clampPath hab Z t (k + 1))
    ((coord k).continuous.comp_continuousOn hZc)
    ((coord (k + 1)).continuous.comp_continuousOn hZc)
    (continuous_primitive' g1 a).continuousOn (continuous_primitive' g2 a).continuousOn
    (continuous_primitive' g3 a).continuousOn
    (fun t ht => by
      have h1 := hasDerivWithinAt_coord (hderiv t ht) k
      convert h1 using 1)
    (fun t ht => by
      have h1 := hasDerivWithinAt_coord (hderiv t ht) (k + 1)
      convert h1 using 1)
    (fun t ht => (hasDerivWithinAt_primitive g1 a t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    (fun t ht => (hasDerivWithinAt_primitive g2 a t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    (fun t ht => (hasDerivWithinAt_primitive g3 a t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    hQ hD
  have hY := integral_clampPath hab Z (fun z => z (k + 1))
  have hW := integral_clampPath hab Z (fun z => max (prev z k) 0)
  have hL := integral_clampPath hab Z (fun z => z (k + 2) ^ 2 / z (k + 1))
  simp only [intervalIntegral.integral_same, sub_zero] at main
  simp only at hY hW hL
  rw [hY, hW, hL] at main
  have harc : 0 ≤ Real.arctan (Z a k / (Real.sqrt μ * Z a (k + 1))) := by
    have h1 := hQ a (left_mem_Icc.2 hab)
    have h2 := hD a (left_mem_Icc.2 hab)
    exact Real.arctan_nonneg.2 (div_nonneg h1 (mul_nonneg (Real.sqrt_nonneg _) h2.le))
  set I1 := ∫ t in a..b, Z t (k + 1) with hI1
  set I2 := ∫ t in a..b, max (prev (Z t) k) 0 with hI2
  set I3 := ∫ t in a..b, Z t (k + 2) ^ 2 / Z t (k + 1) with hI3
  set A1 := Real.arctan (Z a k / (Real.sqrt μ * Z a (k + 1))) with hA1
  linarith

end Obukhov
