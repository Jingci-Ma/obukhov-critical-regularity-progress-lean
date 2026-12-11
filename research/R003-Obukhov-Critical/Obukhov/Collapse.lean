import Obukhov.Blocking

/-!
# A step that starts with a small older wake contracts the front

Notation for a tip phase on `[b,c]`: the site behind the older wake `E = Z_{m-1}` (`prev`),
the older wake `D = Z_m`, the wake `P = Z_{m+1}` (zero at `b`: the phase starts when the previous
tip flips), the tip `-v = Z_{m+2} < 0` with `v(b) = V`, and the ignition site `-w = Z_{m+3} ≤ 0`.

Stage 7 showed that the older-wake factor of `tip_exposure` has no a priori bound, and that the
step after a blocked one could not be controlled because its duration is not bounded. The idea
here is to measure the refilling of the older wake by the decay of the tip instead of by time:

* `refill_le`: `D(t) ≤ D(b) + μ B ∫_b^t P` whenever `0 ≤ P ≤ B` (and `E, D ≥ 0`). Since
  `∫_b^t P ≤ log(V / v(t))` (`ahead_le`), the older wake can only grow by `μ √μ V log(V/v)`
  while the tip decays from `V` to `v`, however long that takes.
* `pair_energy_lower`: the pair energy `P² + μ v²` loses at most what the refill bound allows
  plus the energy handed to the ignition site.
* `clean_angle_closed`: if `D P ≤ ρ (P² + μ v²)` then the tip angle grows at rate
  `≥ (1-ρ) √μ v`, so the exposure is `< π / (2 (1-ρ) √μ)`.
* `clean_step`: if the older wake starts below `ρc √μ V` (a *clean* step) and the parameters
  satisfy one explicit inequality, then the new tip obeys
  `μ w(c)² ≤ κ² V² + μ (w(b) e^{Ξ/√μ})²`, where `κ` is any number with `e^{-L} ≤ κ ≤ 1`.
  Proof: stop at the time where `v = κ V` and use `step_cap` there; up to that time the refill
  is at most `μ √μ V L` and a bootstrap on the exposure keeps the ignition site small.
* `clean_step_bound`, `two_step`, `blocked_then_clean`: the resulting contraction of the front
  over two steps, `v_{n+2} ≤ (κ/μ) v_n + …`, when the second step is clean or the first step is
  strongly blocked. `two_step_quarter`, `blocked_then_clean_quarter`: explicit constants for
  `μ = 1/4` (contraction factor `4/5`).
-/

open Set
open scoped Real

noncomputable section
namespace Obukhov

/-- Integrals of a clamped path agree with those of the path on every initial subinterval. -/
lemma integral_clampPath_of_mem {a b : ℝ} (hab : a ≤ b) (Z : ℝ → L2) (g : L2 → ℝ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ∫ s in a..t, g (clampPath hab Z s) = ∫ s in a..t, g (Z s) := by
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le ht.1] at hs
  simp only [clampPath_of_mem hab Z ⟨hs.1, hs.2.trans ht.2⟩]

/-- Restriction of a solution to a subinterval. -/
lemma sol_restrict {μ a b a' b' : ℝ} {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (ha : a ≤ a') (hb : b' ≤ b) :
    ∀ t ∈ Icc a' b', HasDerivWithinAt Z (F μ (Z t)) (Icc a' b') t := fun t ht =>
  (hZ t ⟨ha.trans ht.1, ht.2.trans hb⟩).mono (Icc_subset_Icc ha hb)

/-- The tip of a phase decreases in magnitude. -/
lemma tip_antitone {μ b c : ℝ} (hμ : 0 ≤ μ) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Icc b c, Z t (m + 2) ≤ 0)
    {r r' : ℝ} (hr : r ∈ Icc b c) (hr' : r' ∈ Icc b c) (hrr : r ≤ r') :
    -(Z r' (m + 2)) ≤ -(Z r (m + 2)) := by
  have h := ahead_le hμ hrr (sol_restrict hZ hr.1 hr'.2) m
  have hI : ∫ t in r..r', -(Z t (m + 1)) ≤ 0 := by
    rw [intervalIntegral.integral_neg, neg_nonpos]
    exact intervalIntegral.integral_nonneg hrr (fun t ht => hP t ⟨hr.1.trans ht.1, ht.2.trans hr'.2⟩)
  have he : Real.exp (∫ t in r..r', -(Z t (m + 1))) ≤ 1 := Real.exp_le_one_iff.2 hI
  have h0 : 0 ≤ -(Z r (m + 2)) := by linarith [hv r hr]
  calc -(Z r' (m + 2)) ≤ -(Z r (m + 2)) * Real.exp (∫ t in r..r', -(Z t (m + 1))) := h
    _ ≤ -(Z r (m + 2)) * 1 := mul_le_mul_of_nonneg_left he h0
    _ = -(Z r (m + 2)) := mul_one _

/-! ### The angle estimate for a clean step -/

/-- Algebraic heart of the clean-step angle estimate: if `d p ≤ ρ (p² + μ V²)`, the tip angle
grows at least at rate `(1-ρ) √μ V`. -/
lemma clean_angle_alg {s μ p V d w ρ : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = μ) (hp : 0 ≤ p)
    (hV : 0 < V) (hdp : d * p ≤ ρ * (p ^ 2 + μ * V ^ 2)) :
    (1 - ρ) * s * V - 1 / (1 + (p / (s * V)) ^ 2) *
      (((μ * V ^ 2 - d * p) * (s * V) - p * (s * (-(μ * w ^ 2) - p * V))) / (s * V) ^ 2) ≤ 0 := by
  subst hs2
  have hsV : 0 < s * V := mul_pos hs hV
  have hQ : 0 < s ^ 2 * V ^ 2 + p ^ 2 := by positivity
  have e : 1 / (1 + (p / (s * V)) ^ 2) *
      (((s ^ 2 * V ^ 2 - d * p) * (s * V) - p * (s * (-(s ^ 2 * w ^ 2) - p * V))) / (s * V) ^ 2)
      = (s * V * (s ^ 2 * V ^ 2 + p ^ 2) - s * d * p * V + s ^ 3 * p * w ^ 2)
          / (s ^ 2 * V ^ 2 + p ^ 2) := by
    field_simp
    ring
  rw [e, sub_nonpos, le_div_iff₀ hQ]
  have h3 : 0 ≤ s ^ 3 * p * w ^ 2 := by positivity
  have h4 : s * V * (d * p) ≤ s * V * (ρ * (p ^ 2 + s ^ 2 * V ^ 2)) :=
    mul_le_mul_of_nonneg_left hdp hsV.le
  nlinarith [h3, h4]

/-- **Clean tip angle, closed interval.** Scalar form: `P ≥ 0` the wake, `v > 0` the tip,
`D` the older wake, `w` the ignition site, `X' = v`. If `D P ≤ ρ (P² + μ v²)` throughout, then
`(1-ρ) √μ (X(b) - X(a)) < π/2 - arctan(P(a)/(√μ v(a)))`. -/
theorem clean_angle_closed {μ a b ρ : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {P v D w X : ℝ → ℝ}
    (hPc : ContinuousOn P (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hXc : ContinuousOn X (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt P (μ * v t ^ 2 - D t * P t) (Ici t) t)
    (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (-(μ * w t ^ 2) - P t * v t) (Ici t) t)
    (hX' : ∀ t ∈ Ico a b, HasDerivWithinAt X (v t) (Ici t) t)
    (hP0 : ∀ t ∈ Icc a b, 0 ≤ P t) (hv0 : ∀ t ∈ Icc a b, 0 < v t)
    (hDP : ∀ t ∈ Ico a b, D t * P t ≤ ρ * (P t ^ 2 + μ * v t ^ 2)) :
    (1 - ρ) * Real.sqrt μ * (X b - X a) <
      π / 2 - Real.arctan (P a / (Real.sqrt μ * v a)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  set s := Real.sqrt μ with hs_def
  set h : ℝ → ℝ := fun t => (1 - ρ) * s * X t - Real.arctan (P t / (s * v t)) with hh_def
  have hθc : ContinuousOn (fun t => Real.arctan (P t / (s * v t))) (Icc a b) := by
    have : ContinuousOn (fun t => P t / (s * v t)) (Icc a b) :=
      hPc.div (continuousOn_const.mul hvc) (fun t ht => (mul_pos hs (hv0 t ht)).ne')
    exact Real.continuous_arctan.comp_continuousOn this
  have hhc : ContinuousOn h (Icc a b) := (continuousOn_const.mul hXc).sub hθc
  have hh' : ∀ t ∈ Ico a b, HasDerivWithinAt h
      ((1 - ρ) * s * v t - 1 / (1 + (P t / (s * v t)) ^ 2) *
        (((μ * v t ^ 2 - D t * P t) * (s * v t) - P t * (s * (-(μ * w t ^ 2) - P t * v t)))
          / (s * v t) ^ 2)) (Ici t) t := by
    intro t ht
    have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hq := (hv' t ht).const_mul s
    have hρ' := (hP' t ht).div hq (mul_pos hs (hv0 t htc)).ne'
    have hθ' := (Real.hasDerivAt_arctan (P t / (s * v t))).comp_hasDerivWithinAt t hρ'
    exact ((hX' t ht).const_mul ((1 - ρ) * s)).sub hθ'
  have key := image_le_of_deriv_right_le_deriv_boundary hhc hh'
    (B := fun _ => h a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
      exact clean_angle_alg hs hs2 (hP0 t htc) (hv0 t htc) (hDP t ht))
  have hb := key (right_mem_Icc.2 hab)
  have hlt := Real.arctan_lt_pi_div_two (P b / (s * v b))
  simp only [hh_def] at hb
  have e : (1 - ρ) * s * (X b - X a) = (1 - ρ) * s * X b - (1 - ρ) * s * X a := by ring
  rw [e]
  linarith

/-! ### Refilling of the older wake and the pair energy -/

/-- **Refill bound.** While the site behind the older wake and the older wake are nonnegative
and the wake satisfies `0 ≤ Z_{m+1} ≤ B`, the older wake grows at most by `μ B ∫ Z_{m+1}`. -/
theorem refill_le {μ a b B : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {m : ℕ}
    (hE : ∀ t ∈ Icc a b, 0 ≤ prev (Z t) m) (hD : ∀ t ∈ Icc a b, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (hPB : ∀ t ∈ Icc a b, Z t (m + 1) ≤ B) :
    ∀ t ∈ Icc a b, Z t m ≤ Z a m + μ * B * ∫ s in a..t, Z s (m + 1) := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have hcm : ∀ t ∈ Icc a b, clampPath hab Z t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have g1 : Continuous (fun t => clampPath hab Z t (m + 1)) := continuous_coord_comp hc (m + 1)
  have h := le_mul_exp_integral_Icc
    (y := fun t => Z t m - μ * B * ∫ s in a..t, clampPath hab Z s (m + 1))
    (y' := fun t => F μ (Z t) m - μ * B * clampPath hab Z t (m + 1)) (b := fun _ => 0)
    (a := a) (T := b) continuous_const
    (((coord m).continuous.comp_continuousOn hZc).sub
      (continuousOn_const.mul (continuous_primitive' g1 a).continuousOn))
    (fun t ht => ((hasDerivWithinAt_coord (hZ t (Ico_subset_Icc_self ht)) m).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)).sub ((hasDerivWithinAt_primitive g1 a t _).const_mul (μ * B)))
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      dsimp only
      rw [hcm t htc]
      simp only [F_apply, zero_mul]
      have e1 := mul_nonneg (hE t htc) (hD t htc)
      have e2 : Z t (m + 1) ^ 2 ≤ B * Z t (m + 1) := by nlinarith [hP t htc, hPB t htc]
      nlinarith [mul_le_mul_of_nonneg_left e2 hμ])
  intro t ht
  have h' := h t ht
  have hI := integral_clampPath_of_mem hab Z (fun z => z (m + 1)) ht
  simp only [intervalIntegral.integral_zero, Real.exp_zero, mul_one,
    intervalIntegral.integral_same, mul_zero, sub_zero] at h' hI
  rw [hI] at h'
  linarith

/-- **Pair energy from below.** Under the hypotheses of `refill_le`, the pair energy
`Z_{m+1}² + μ Z_{m+2}²` has lost at most `B (2 D(a) I + μ B I²)` (refilling of the older wake,
`I = ∫ Z_{m+1}`) plus `2 μ² ∫ (-Z_{m+2}) Z_{m+3}²` (energy handed to the site ahead). -/
theorem pair_energy_lower {μ a b B : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {m : ℕ}
    (hE : ∀ t ∈ Icc a b, 0 ≤ prev (Z t) m) (hD : ∀ t ∈ Icc a b, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (hPB : ∀ t ∈ Icc a b, Z t (m + 1) ≤ B) :
    ∀ t ∈ Icc a b, Z a (m + 1) ^ 2 + μ * Z a (m + 2) ^ 2 ≤
      Z t (m + 1) ^ 2 + μ * Z t (m + 2) ^ 2
        + B * (2 * Z a m * (∫ s in a..t, Z s (m + 1)) + μ * B * (∫ s in a..t, Z s (m + 1)) ^ 2)
        + 2 * μ ^ 2 * ∫ s in a..t, -(Z s (m + 2)) * Z s (m + 3) ^ 2 := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have hcm : ∀ t ∈ Icc a b, clampPath hab Z t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have g1 : Continuous (fun t => clampPath hab Z t (m + 1)) := continuous_coord_comp hc (m + 1)
  have g2 : Continuous (fun t => -(clampPath hab Z t (m + 2)) * clampPath hab Z t (m + 3) ^ 2) :=
    (continuous_coord_comp hc (m + 2)).neg.mul ((continuous_coord_comp hc (m + 3)).pow 2)
  have hc1 := (coord (m + 1)).continuous.comp_continuousOn hZc
  have hc2 := (coord (m + 2)).continuous.comp_continuousOn hZc
  have hrefill := refill_le hμ hab hZ hE hD hP hPB
  set I : ℝ → ℝ := fun r => ∫ s in a..r, clampPath hab Z s (m + 1) with hIdef
  set J : ℝ → ℝ := fun r => ∫ s in a..r,
    -(clampPath hab Z s (m + 2)) * clampPath hab Z s (m + 3) ^ 2 with hJdef
  have hI' : ∀ t, HasDerivAt I (clampPath hab Z t (m + 1)) t := fun t =>
    (g1.integral_hasStrictDerivAt a t).hasDerivAt
  have hJ' : ∀ t, HasDerivAt J (-(clampPath hab Z t (m + 2)) * clampPath hab Z t (m + 3) ^ 2) t :=
    fun t => (g2.integral_hasStrictDerivAt a t).hasDerivAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun t => (hI' t).continuousAt
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun t => (hJ' t).continuousAt
  set D0 := Z a m with hD0
  have h := le_mul_exp_integral_Icc
    (y := fun t => -(Z t (m + 1) ^ 2 + μ * Z t (m + 2) ^ 2
        + B * (2 * D0 * I t + μ * B * I t ^ 2) + 2 * μ ^ 2 * J t))
    (y' := fun t => 2 * (Z t m * Z t (m + 1) ^ 2)
        - 2 * B * (D0 + μ * B * I t) * Z t (m + 1))
    (b := fun _ => 0) (a := a) (T := b) continuous_const
    (((((hc1.pow 2).add (continuousOn_const.mul (hc2.pow 2))).add
      (continuousOn_const.mul ((continuousOn_const.mul hIc.continuousOn).add
        (continuousOn_const.mul (hIc.continuousOn.pow 2))))).add
      (continuousOn_const.mul hJc.continuousOn)).neg)
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have hd := hZ t htc
      have h1 := (hasDerivWithinAt_coord hd (m + 1)).pow 2
      have h2 := ((hasDerivWithinAt_coord hd (m + 2)).pow 2).const_mul μ
      have h3 := (((hI' t).const_mul (2 * D0)).add (((hI' t).pow 2).const_mul (μ * B))).const_mul B
      have h4 := (hJ' t).const_mul (2 * μ ^ 2)
      have h5 := (((h1.add h2).add h3.hasDerivWithinAt).add h4.hasDerivWithinAt).neg
      have h6 := h5.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
      convert h6 using 1
      dsimp only
      rw [hcm t htc]
      simp only [F_apply, prev_succ]
      push_cast
      ring)
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have hIt : I t = ∫ s in a..t, Z s (m + 1) := integral_clampPath_of_mem hab Z (fun z => z (m + 1)) htc
      have hr := hrefill t htc
      rw [← hIt] at hr
      have hP0 := hP t htc
      have hB0 : 0 ≤ B := (hP t htc).trans (hPB t htc)
      have e2 : Z t (m + 1) ^ 2 ≤ B * Z t (m + 1) := by nlinarith [hPB t htc]
      have e3 : Z t m * Z t (m + 1) ^ 2 ≤ Z t m * (B * Z t (m + 1)) :=
        mul_le_mul_of_nonneg_left e2 (hD t htc)
      have e4 : Z t m * (B * Z t (m + 1)) ≤ (D0 + μ * B * I t) * (B * Z t (m + 1)) :=
        mul_le_mul_of_nonneg_right hr (mul_nonneg hB0 hP0)
      simp only [zero_mul]
      nlinarith [e3, e4])
  intro t ht
  have h' := h t ht
  have hIt : I t = ∫ s in a..t, Z s (m + 1) := integral_clampPath_of_mem hab Z (fun z => z (m + 1)) ht
  have hJt : J t = ∫ s in a..t, -(Z s (m + 2)) * Z s (m + 3) ^ 2 :=
    integral_clampPath_of_mem hab Z (fun z => -(z (m + 2)) * z (m + 3) ^ 2) ht
  have hIa : I a = 0 := by simp [hIdef]
  have hJa : J a = 0 := by simp [hJdef]
  simp only [intervalIntegral.integral_zero, Real.exp_zero, mul_one, hIa, hJa] at h'
  rw [← hIt, ← hJt]
  nlinarith [h']

/-! ### The clean step -/

/-- Algebra of the clean step: from the refill bound, the pair-energy bound and the parameter
inequality, the older wake satisfies `D P ≤ ρ (P² + μ v²)`. -/
lemma clean_pointwise {μ s V D₀ L η ρ Ξ ρc D P v I J : ℝ} (hs : 0 < s) (hμs : μ = s * s)
    (hV : 0 < V) (hD0c : D₀ ≤ ρc * s * V) (hρ : 0 ≤ ρ) (hρc : 0 ≤ ρc)
    (hI0 : 0 ≤ I) (hIL : I ≤ L) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hDle : D ≤ D₀ + μ * (s * V) * I)
    (hpe : μ * V ^ 2 ≤ P ^ 2 + μ * v ^ 2 + s * V * (2 * D₀ * I + μ * (s * V) * I ^ 2)
      + 2 * μ ^ 2 * J)
    (hJ : J ≤ η ^ 2 * V ^ 2 * (Ξ / s))
    (hpar : (ρc + μ * L) ^ 2 ≤ ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * s * η ^ 2 * Ξ)) :
    D * P ≤ ρ * (P ^ 2 + μ * v ^ 2) := by
  have hμ0 : 0 ≤ μ := by rw [hμs]; positivity
  have hsV : 0 ≤ s * V := by positivity
  have hD₀ : 0 ≤ D₀ + μ * (s * V) * I := hD.trans hDle
  -- refill and fuel terms of the pair-energy bound
  have e1 : s * V * (2 * D₀ * I + μ * (s * V) * I ^ 2) ≤
      μ * V ^ 2 * (2 * ρc * L + μ * L ^ 2) := by
    have f0 : D₀ * I ≤ (ρc * s * V) * I := mul_le_mul_of_nonneg_right hD0c hI0
    have f1 : (ρc * s * V) * I ≤ (ρc * s * V) * L :=
      mul_le_mul_of_nonneg_left hIL (by positivity)
    have f2 : I ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hI0 hIL 2
    have f3 : s * V * (2 * (D₀ * I)) ≤ s * V * (2 * ((ρc * s * V) * L)) :=
      mul_le_mul_of_nonneg_left (by linarith) hsV
    have f4 : μ * (s * V) * (s * V) * I ^ 2 ≤ μ * (s * V) * (s * V) * L ^ 2 :=
      mul_le_mul_of_nonneg_left f2 (by positivity)
    have e : μ * V ^ 2 * (2 * ρc * L + μ * L ^ 2) =
        s * V * (2 * ((ρc * s * V) * L)) + μ * (s * V) * (s * V) * L ^ 2 := by
      rw [hμs]; ring
    have e' : s * V * (2 * D₀ * I + μ * (s * V) * I ^ 2) =
        s * V * (2 * (D₀ * I)) + μ * (s * V) * (s * V) * I ^ 2 := by ring
    rw [e, e']
    linarith
  have e2 : 2 * μ ^ 2 * J ≤ μ * V ^ 2 * (2 * s * η ^ 2 * Ξ) := by
    have f1 : 2 * μ ^ 2 * J ≤ 2 * μ ^ 2 * (η ^ 2 * V ^ 2 * (Ξ / s)) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    have e : 2 * μ ^ 2 * (η ^ 2 * V ^ 2 * (Ξ / s)) = μ * V ^ 2 * (2 * s * η ^ 2 * Ξ) := by
      rw [hμs]; field_simp
    linarith
  have hR2n : 0 ≤ P ^ 2 + μ * v ^ 2 := by positivity
  have hRmin : μ * V ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * s * η ^ 2 * Ξ) ≤
      P ^ 2 + μ * v ^ 2 := by
    have e : μ * V ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * s * η ^ 2 * Ξ) =
        μ * V ^ 2 - μ * V ^ 2 * (2 * ρc * L + μ * L ^ 2) - μ * V ^ 2 * (2 * s * η ^ 2 * Ξ) := by
      ring
    rw [e]
    linarith
  have hDle' : D ≤ s * V * (ρc + μ * L) := by
    have f1 : μ * (s * V) * I ≤ μ * (s * V) * L := mul_le_mul_of_nonneg_left hIL (by positivity)
    have : s * V * (ρc + μ * L) = ρc * s * V + μ * (s * V) * L := by ring
    rw [this]
    linarith
  have hD2 : D ^ 2 ≤ ρ ^ 2 * (P ^ 2 + μ * v ^ 2) := by
    have f1 : D ^ 2 ≤ (s * V * (ρc + μ * L)) ^ 2 := pow_le_pow_left₀ hD hDle' 2
    have f2 : (s * V * (ρc + μ * L)) ^ 2 = μ * V ^ 2 * (ρc + μ * L) ^ 2 := by rw [hμs]; ring
    have f3 : μ * V ^ 2 * (ρc + μ * L) ^ 2 ≤
        μ * V ^ 2 * (ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * s * η ^ 2 * Ξ)) :=
      mul_le_mul_of_nonneg_left hpar (by positivity)
    have f4 : ρ ^ 2 * (μ * V ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * s * η ^ 2 * Ξ)) ≤
        ρ ^ 2 * (P ^ 2 + μ * v ^ 2) := mul_le_mul_of_nonneg_left hRmin (sq_nonneg _)
    have e : μ * V ^ 2 * (ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * s * η ^ 2 * Ξ)) =
        ρ ^ 2 * (μ * V ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * s * η ^ 2 * Ξ)) := by ring
    linarith
  have hP2 : P ^ 2 ≤ P ^ 2 + μ * v ^ 2 := by
    have := mul_nonneg hμ0 (sq_nonneg v)
    linarith
  have hprod : (D * P) ^ 2 ≤ (ρ * (P ^ 2 + μ * v ^ 2)) ^ 2 :=
    calc (D * P) ^ 2 = D ^ 2 * P ^ 2 := by ring
      _ ≤ (ρ ^ 2 * (P ^ 2 + μ * v ^ 2)) * (P ^ 2 + μ * v ^ 2) :=
        mul_le_mul hD2 hP2 (sq_nonneg _) (by positivity)
      _ = (ρ * (P ^ 2 + μ * v ^ 2)) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (mul_nonneg hD hP) (mul_nonneg hρ hR2n) two_ne_zero).1 hprod

/-- **Clean region.** On an initial interval `[b,t']` of a step that starts at a flip, where the
tip is still at least `κ V`, the ignited fuel at most `η V` and the exposure at most `Ξ/√μ`,
the older wake satisfies `D P ≤ ρ (P² + μ v²)`. -/
theorem clean_region_DP {μ b t' κ L η ρ Ξ ρc V D₀ : ℝ} (hμ : 0 < μ) (hbt : b ≤ t')
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b t', HasDerivWithinAt Z (F μ (Z t)) (Icc b t') t) {m : ℕ}
    (hE : ∀ t ∈ Icc b t', 0 ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b t', 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b t', 0 ≤ Z t (m + 1)) (hw : ∀ t ∈ Icc b t', Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) (hD0 : Z b m = D₀)
    (hVpos : 0 < V) (hκL : Real.exp (-L) ≤ κ) (hρ : 0 ≤ ρ) (hρc : 0 ≤ ρc)
    (hD0c : D₀ ≤ ρc * Real.sqrt μ * V)
    (hpar : (ρc + μ * L) ^ 2 ≤
      ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * Real.sqrt μ * η ^ 2 * Ξ))
    (hreg : ∀ t ∈ Icc b t', κ * V ≤ -(Z t (m + 2)))
    (hwsmall : ∀ t ∈ Icc b t', -(Z t (m + 3)) ≤ η * V)
    (hXle : ∀ t ∈ Icc b t', (∫ r in b..t, -(Z r (m + 2))) ≤ Ξ / Real.sqrt μ) :
    ∀ t ∈ Icc b t',
      Z t m * Z t (m + 1) ≤ ρ * (Z t (m + 1) ^ 2 + μ * (-(Z t (m + 2))) ^ 2) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hμs : μ = Real.sqrt μ * Real.sqrt μ := (Real.mul_self_sqrt hμ.le).symm
  have hκ : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκL
  have hμ0 : 0 ≤ μ := hμ.le
  have hvle : ∀ t ∈ Icc b t', Z t (m + 2) ≤ 0 := fun t ht => by
    have h1 := hreg t ht
    have h2 := mul_pos hκ hVpos
    linarith
  have hPB : ∀ t ∈ Icc b t', Z t (m + 1) ≤ Real.sqrt μ * V := by
    intro t ht
    have hpe := pair_energy ht.1 (sol_restrict hZ le_rfl ht.2) (k := m)
      (fun r hr => hD r ⟨hr.1, hr.2.trans ht.2⟩) (fun r hr => hvle r ⟨hr.1, hr.2.trans ht.2⟩)
    rw [hP0, hV] at hpe
    have h1 : Z t (m + 1) ^ 2 ≤ (Real.sqrt μ * V) ^ 2 := by
      have e : (Real.sqrt μ * V) ^ 2 = μ * V ^ 2 := by rw [mul_pow, hs2]
      have e2 : (0 : ℝ) ^ 2 + μ * (-V) ^ 2 = μ * V ^ 2 := by ring
      have h3 := mul_nonneg hμ0 (sq_nonneg (Z t (m + 2)))
      rw [e]
      linarith
    exact (pow_le_pow_iff_left₀ (hP t ht) (by positivity) two_ne_zero).1 h1
  have hrefill := refill_le hμ0 hbt hZ hE hD hP hPB
  have hpel := pair_energy_lower hμ0 hbt hZ hE hD hP hPB
  have hZc : ContinuousOn Z (Icc b t') := fun t ht => (hZ t ht).continuousWithinAt
  intro t ht
  have hIL : ∫ r in b..t, Z r (m + 1) ≤ L := by
    have hal : -(Z t (m + 2)) ≤ -(Z b (m + 2)) * Real.exp (∫ r in b..t, -(Z r (m + 1))) :=
      ahead_le hμ0 ht.1 (sol_restrict hZ le_rfl ht.2) m
    rw [hV, neg_neg, intervalIntegral.integral_neg] at hal
    have h1 : κ * V ≤ V * Real.exp (-(∫ r in b..t, Z r (m + 1))) := (hreg t ht).trans hal
    have h2 : κ ≤ Real.exp (-(∫ r in b..t, Z r (m + 1))) := by
      rw [mul_comm] at h1
      exact le_of_mul_le_mul_left h1 hVpos
    have h3 := Real.exp_le_exp.1 (hκL.trans h2)
    linarith
  have hI0 : 0 ≤ ∫ r in b..t, Z r (m + 1) :=
    intervalIntegral.integral_nonneg ht.1 (fun r hr => hP r ⟨hr.1, hr.2.trans ht.2⟩)
  have hJle : (∫ r in b..t, -(Z r (m + 2)) * Z r (m + 3) ^ 2) ≤
      η ^ 2 * V ^ 2 * (Ξ / Real.sqrt μ) := by
    have hcont1 : ContinuousOn (fun r => -(Z r (m + 2)) * Z r (m + 3) ^ 2) (Icc b t) :=
      ((((coord (m + 2)).continuous.comp_continuousOn hZc).neg).mul
        (((coord (m + 3)).continuous.comp_continuousOn hZc).pow 2)).mono
        (Icc_subset_Icc_right ht.2)
    have hcont2 : ContinuousOn (fun r => -(Z r (m + 2)) * (η * V) ^ 2) (Icc b t) :=
      ((((coord (m + 2)).continuous.comp_continuousOn hZc).neg).mul continuousOn_const).mono
        (Icc_subset_Icc_right ht.2)
    have h1 : (∫ r in b..t, -(Z r (m + 2)) * Z r (m + 3) ^ 2) ≤
        ∫ r in b..t, -(Z r (m + 2)) * (η * V) ^ 2 := by
      apply intervalIntegral.integral_mono_on ht.1
        (hcont1.intervalIntegrable_of_Icc ht.1) (hcont2.intervalIntegrable_of_Icc ht.1)
      intro r hr
      have hrc : r ∈ Icc b t' := ⟨hr.1, hr.2.trans ht.2⟩
      have hv0 : 0 ≤ -(Z r (m + 2)) := by linarith [hvle r hrc]
      have hw1 := hwsmall r hrc
      have hw2 : 0 ≤ -(Z r (m + 3)) := by linarith [hw r hrc]
      have h3 : Z r (m + 3) ^ 2 ≤ (η * V) ^ 2 := by
        have : Z r (m + 3) ^ 2 = (-(Z r (m + 3))) ^ 2 := by ring
        rw [this]
        exact pow_le_pow_left₀ hw2 hw1 2
      exact mul_le_mul_of_nonneg_left h3 hv0
    have h2 : ∫ r in b..t, -(Z r (m + 2)) * (η * V) ^ 2 =
        (∫ r in b..t, -(Z r (m + 2))) * (η * V) ^ 2 := intervalIntegral.integral_mul_const _ _
    have h3 := hXle t ht
    calc (∫ r in b..t, -(Z r (m + 2)) * Z r (m + 3) ^ 2)
        ≤ ∫ r in b..t, -(Z r (m + 2)) * (η * V) ^ 2 := h1
      _ = (∫ r in b..t, -(Z r (m + 2))) * (η * V) ^ 2 := h2
      _ ≤ (Ξ / Real.sqrt μ) * (η * V) ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = η ^ 2 * V ^ 2 * (Ξ / Real.sqrt μ) := by ring
  have hpe := hpel t ht
  rw [hP0, hV, hD0] at hpe
  have hDle := hrefill t ht
  rw [hD0] at hDle
  have hpe' : μ * V ^ 2 ≤ Z t (m + 1) ^ 2 + μ * (-(Z t (m + 2))) ^ 2 +
      Real.sqrt μ * V * (2 * D₀ * (∫ r in b..t, Z r (m + 1)) +
        μ * (Real.sqrt μ * V) * (∫ r in b..t, Z r (m + 1)) ^ 2) +
      2 * μ ^ 2 * (∫ r in b..t, -(Z r (m + 2)) * Z r (m + 3) ^ 2) := by
    have e1 : (0 : ℝ) ^ 2 + μ * (-V) ^ 2 = μ * V ^ 2 := by ring
    have e2 : (-(Z t (m + 2))) ^ 2 = Z t (m + 2) ^ 2 := by ring
    rw [e1] at hpe
    rw [e2]
    linarith
  exact clean_pointwise hs hμs hVpos hD0c hρ hρc hI0 hIL (hD t ht) (hP t ht) hDle hpe' hJle hpar

/-- **Clean exposure.** Under the hypotheses of `clean_region_DP` on `[b,t']`,
`(1-ρ) √μ ∫_b^{t'} |tip| < π/2`. -/
theorem clean_exposure {μ b t' κ L η ρ Ξ ρc V D₀ : ℝ} (hμ : 0 < μ) (hbt : b ≤ t')
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b t', HasDerivWithinAt Z (F μ (Z t)) (Icc b t') t) {m : ℕ}
    (hE : ∀ t ∈ Icc b t', 0 ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b t', 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b t', 0 ≤ Z t (m + 1)) (hw : ∀ t ∈ Icc b t', Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) (hD0 : Z b m = D₀)
    (hVpos : 0 < V) (hκL : Real.exp (-L) ≤ κ) (hρ : 0 ≤ ρ) (hρc : 0 ≤ ρc)
    (hD0c : D₀ ≤ ρc * Real.sqrt μ * V)
    (hpar : (ρc + μ * L) ^ 2 ≤
      ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * Real.sqrt μ * η ^ 2 * Ξ))
    (hreg : ∀ t ∈ Icc b t', κ * V ≤ -(Z t (m + 2)))
    (hwsmall : ∀ t ∈ Icc b t', -(Z t (m + 3)) ≤ η * V)
    (hXle : ∀ t ∈ Icc b t', (∫ r in b..t, -(Z r (m + 2))) ≤ Ξ / Real.sqrt μ) :
    (1 - ρ) * Real.sqrt μ * ∫ t in b..t', -(Z t (m + 2)) < π / 2 := by
  have hDP := clean_region_DP hμ hbt hZ hE hD hP hw hP0 hV hD0 hVpos hκL hρ hρc hD0c hpar
    hreg hwsmall hXle
  have hκ : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκL
  have hvpos : ∀ t ∈ Icc b t', 0 < -(Z t (m + 2)) := fun t ht =>
    lt_of_lt_of_le (mul_pos hκ hVpos) (hreg t ht)
  have hZc : ContinuousOn Z (Icc b t') := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hbt Z) := continuous_clampPath hbt hZc
  have hcm : ∀ t ∈ Icc b t', clampPath hbt Z t = Z t := fun t ht => clampPath_of_mem hbt Z ht
  have gX : Continuous (fun t => -(clampPath hbt Z t (m + 2))) :=
    (continuous_coord_comp hc (m + 2)).neg
  have hderiv : ∀ t ∈ Ico b t', HasDerivWithinAt Z (F μ (Z t)) (Ici t) t := fun t ht =>
    (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hang := clean_angle_closed hμ hbt (ρ := ρ) (P := fun t => Z t (m + 1))
    (v := fun t => -(Z t (m + 2))) (D := fun t => Z t m) (w := fun t => Z t (m + 3))
    (X := fun r => ∫ t in b..r, -(clampPath hbt Z t (m + 2)))
    ((coord (m + 1)).continuous.comp_continuousOn hZc)
    (((coord (m + 2)).continuous.comp_continuousOn hZc).neg)
    (continuous_primitive' gX b).continuousOn
    (fun t ht => by
      have h1 := hasDerivWithinAt_coord (hderiv t ht) (m + 1)
      convert h1 using 1
      simp only [F_apply, prev_succ]; ring)
    (fun t ht => by
      have h1 := (hasDerivWithinAt_coord (hderiv t ht) (m + 2)).neg
      convert h1 using 1
      simp only [F_apply, prev_succ]; ring)
    (fun t ht => (hasDerivWithinAt_primitive gX b t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    hP hvpos (fun t ht => hDP t (Ico_subset_Icc_self ht))
  have hX := integral_clampPath hbt Z (fun z => -(z (m + 2)))
  simp only [intervalIntegral.integral_same, sub_zero, hP0, zero_div, Real.arctan_zero] at hang
  simp only at hX
  rw [hX] at hang
  exact hang

/-- **Clean step.** A tip phase on `[b,c]` that starts at the flip of the previous tip
(`Z_{m+1}(b) = 0`), with tip `V = -Z_{m+2}(b) > 0`, older wake `D₀ = Z_m(b) ≤ ρc √μ V`,
ignited fuel `w₀ = -Z_{m+3}(b)`, and nonnegative sites behind the tip. Let `e^{-L} ≤ κ ≤ 1`,
`0 ≤ ρ < 1`, `π/2 ≤ (1-ρ) Ξ` and assume the parameter inequality `hpar`. If the front is large
compared with the ignited fuel (`w₀ e^{Ξ/√μ} ≤ η V`), then at the end of the phase (the tip may
have flipped or not) `μ Z_{m+3}(c)² ≤ κ² V² + μ (w₀ e^{Ξ/√μ})²`. -/
theorem clean_step {μ b c κ L η ρ Ξ ρc V D₀ w₀ : ℝ} (hμ : 0 < μ) (hbc : b < c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc b c, 0 ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico b c, Z t (m + 2) < 0)
    (hvc : Z c (m + 2) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) (hD0 : Z b m = D₀)
    (hw0 : Z b (m + 3) = -w₀)
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hρc : 0 ≤ ρc)
    (hD0c : D₀ ≤ ρc * Real.sqrt μ * V)
    (hpar : (ρc + μ * L) ^ 2 ≤
      ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * Real.sqrt μ * η ^ 2 * Ξ))
    (hbig : w₀ * Real.exp (Ξ / Real.sqrt μ) ≤ η * V) :
    μ * Z c (m + 3) ^ 2 ≤ κ ^ 2 * V ^ 2 + μ * (w₀ * Real.exp (Ξ / Real.sqrt μ)) ^ 2 := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hμ0 : 0 ≤ μ := hμ.le
  have hκ : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκL
  have hbc' : b ≤ c := hbc.le
  have hbmem : b ∈ Icc b c := left_mem_Icc.2 hbc'
  have hcmem : c ∈ Icc b c := right_mem_Icc.2 hbc'
  have hVpos : 0 < V := by have := hv b (left_mem_Ico.2 hbc); linarith
  have hw0n : 0 ≤ w₀ := by have := hw b hbmem; linarith
  have hvle : ∀ t ∈ Icc b c, Z t (m + 2) ≤ 0 := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact hvc
    · exact (hv t ⟨ht.1, h⟩).le
  have hZc : ContinuousOn Z (Icc b c) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hbc' Z) := continuous_clampPath hbc' hZc
  have hcm : ∀ t ∈ Icc b c, clampPath hbc' Z t = Z t := fun t ht => clampPath_of_mem hbc' Z ht
  have gX : Continuous (fun t => -(clampPath hbc' Z t (m + 2))) :=
    (continuous_coord_comp hc (m + 2)).neg
  set X : ℝ → ℝ := fun r => ∫ t in b..r, -(clampPath hbc' Z t (m + 2)) with hXdef
  have hXc : Continuous X := continuous_primitive' gX b
  have hXeq : ∀ r ∈ Icc b c, X r = ∫ t in b..r, -(Z t (m + 2)) := fun r hr =>
    integral_clampPath_of_mem hbc' Z (fun z => -(z (m + 2))) hr
  have hX0 : X b = 0 := by simp [hXdef]
  have hXmono : ∀ r ∈ Icc b c, ∀ r' ∈ Icc b c, r ≤ r' → X r ≤ X r' := by
    intro r hr r' hr' hrr
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := b) (b := r) (c := r')
      (gX.intervalIntegrable _ _) (gX.intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ t in r..r', -(clampPath hbc' Z t (m + 2)) :=
      intervalIntegral.integral_nonneg hrr (fun t ht => by
        rw [hcm t ⟨hr.1.trans ht.1, ht.2.trans hr'.2⟩]
        linarith [hvle t ⟨hr.1.trans ht.1, ht.2.trans hr'.2⟩])
    simp only [hXdef]
    linarith
  -- **Bootstrap.** While the tip is at least `κ V`, the exposure satisfies `√μ X ≤ Ξ`.
  have boot : ∀ T ∈ Icc b c, (∀ t ∈ Icc b T, κ * V ≤ -(Z t (m + 2))) →
      Real.sqrt μ * X T ≤ Ξ := by
    intro T hT hreg
    by_contra hcon
    push_neg at hcon
    have hcont : ContinuousOn (fun r => Real.sqrt μ * X r) (Icc b T) :=
      (continuous_const.mul hXc).continuousOn
    have hΞ0 : 0 ≤ Ξ := by
      by_contra h0
      push_neg at h0
      have : (1 - ρ) * Ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le
      linarith [Real.pi_pos]
    obtain ⟨t', ht', hXt'⟩ : Ξ ∈ (fun r => Real.sqrt μ * X r) '' Icc b T :=
      intermediate_value_Icc hT.1 hcont ⟨by simp only [hX0, mul_zero]; exact hΞ0, hcon.le⟩
    simp only at hXt'
    have hT'c : t' ∈ Icc b c := ⟨ht'.1, ht'.2.trans hT.2⟩
    have hsub : Icc b t' ⊆ Icc b c := Icc_subset_Icc_right hT'c.2
    have hXle : ∀ t ∈ Icc b t', (∫ r in b..t, -(Z r (m + 2))) ≤ Ξ / Real.sqrt μ := by
      intro t ht
      rw [← hXeq t (hsub ht), le_div_iff₀ hs]
      have h1 := hXmono t (hsub ht) t' hT'c ht.2
      have h2 := mul_le_mul_of_nonneg_left h1 hs.le
      linarith
    have hwsmall : ∀ t ∈ Icc b t', -(Z t (m + 3)) ≤ η * V := by
      intro t ht
      have hal : -(Z t (m + 3)) ≤ -(Z b (m + 3)) * Real.exp (∫ r in b..t, -(Z r (m + 2))) :=
        ahead_le hμ0 ht.1 (sol_restrict hZ le_rfl (ht.2.trans hT'c.2)) (m + 1)
      rw [hw0, neg_neg] at hal
      calc -(Z t (m + 3)) ≤ w₀ * Real.exp (∫ r in b..t, -(Z r (m + 2))) := hal
        _ ≤ w₀ * Real.exp (Ξ / Real.sqrt μ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hXle t ht)) hw0n
        _ ≤ η * V := hbig
    have hexp := clean_exposure hμ ht'.1 (sol_restrict hZ le_rfl hT'c.2)
      (fun t ht => hE t (hsub ht)) (fun t ht => hD t (hsub ht)) (fun t ht => hP t (hsub ht))
      (fun t ht => hw t (hsub ht)) hP0 hV hD0 hVpos hκL hρ hρc hD0c hpar
      (fun t ht => hreg t ⟨ht.1, ht.2.trans ht'.2⟩) hwsmall hXle
    rw [← hXeq t' hT'c] at hexp
    have e : (1 - ρ) * Real.sqrt μ * X t' = (1 - ρ) * (Real.sqrt μ * X t') := by ring
    rw [e, hXt'] at hexp
    linarith
  by_cases hcase : κ * V ≤ -(Z c (m + 2))
  · -- the tip is still at least `κ V` at `c`
    have hreg : ∀ t ∈ Icc b c, κ * V ≤ -(Z t (m + 2)) := fun t ht =>
      hcase.trans (tip_antitone hμ0 hZ hP hvle ht hcmem ht.2)
    have hXc' := boot c hcmem hreg
    have hal : -(Z c (m + 3)) ≤ -(Z b (m + 3)) * Real.exp (∫ r in b..c, -(Z r (m + 2))) :=
      ahead_le hμ0 hbc' hZ (m + 1)
    rw [hw0, neg_neg, ← hXeq c hcmem] at hal
    have hXc'' : X c ≤ Ξ / Real.sqrt μ := by rw [le_div_iff₀ hs]; linarith
    have h1 : -(Z c (m + 3)) ≤ w₀ * Real.exp (Ξ / Real.sqrt μ) :=
      hal.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hXc'') hw0n)
    have h0 : 0 ≤ -(Z c (m + 3)) := by linarith [hw c hcmem]
    have h2 : Z c (m + 3) ^ 2 ≤ (w₀ * Real.exp (Ξ / Real.sqrt μ)) ^ 2 := by
      have : Z c (m + 3) ^ 2 = (-(Z c (m + 3))) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ h0 h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hμ0
    have h4 := sq_nonneg (κ * V)
    have e : (κ * V) ^ 2 = κ ^ 2 * V ^ 2 := by ring
    linarith
  · push_neg at hcase
    have hvcont : ContinuousOn (fun t => -(Z t (m + 2))) (Icc b c) :=
      ((coord (m + 2)).continuous.comp_continuousOn hZc).neg
    have hκV : κ * V ≤ -(Z b (m + 2)) := by
      rw [hV, neg_neg]
      have := mul_le_mul_of_nonneg_right hκ1 hVpos.le
      linarith
    obtain ⟨T, hT, hvT⟩ : κ * V ∈ (fun t => -(Z t (m + 2))) '' Icc b c :=
      intermediate_value_Icc' hbc' hvcont ⟨hcase.le, hκV⟩
    simp only at hvT
    have hreg : ∀ t ∈ Icc b T, κ * V ≤ -(Z t (m + 2)) := fun t ht => by
      rw [← hvT]
      exact tip_antitone hμ0 hZ hP hvle ⟨ht.1, ht.2.trans hT.2⟩ hT ht.2
    have hXT := boot T hT hreg
    have hcap : μ * Z c (m + 3) ^ 2 ≤ Z T (m + 2) ^ 2 +
        μ * (Z b (m + 3) * Real.exp (∫ r in b..T, -(Z r (m + 2)))) ^ 2 :=
      step_cap hμ0 hZ (k := m + 1) hP hw hT
    rw [hw0, ← hXeq T hT] at hcap
    have hZT : Z T (m + 2) ^ 2 = κ ^ 2 * V ^ 2 := by
      have : Z T (m + 2) = -(κ * V) := by linarith
      rw [this]; ring
    have hXT' : X T ≤ Ξ / Real.sqrt μ := by rw [le_div_iff₀ hs]; linarith
    have h3 : (-w₀ * Real.exp (X T)) ^ 2 ≤ (w₀ * Real.exp (Ξ / Real.sqrt μ)) ^ 2 := by
      have e1 : (-w₀ * Real.exp (X T)) ^ 2 = (w₀ * Real.exp (X T)) ^ 2 := by ring
      rw [e1]
      exact pow_le_pow_left₀ (mul_nonneg hw0n (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hXT') hw0n) 2
    have h4 := mul_le_mul_of_nonneg_left h3 hμ0
    rw [hZT] at hcap
    linarith

/-- From `μ x² ≤ A² + μ B²` with `x, A, B ≥ 0`: `x ≤ A/√μ + B`. -/
lemma le_of_mu_sq {μ x A B : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : μ * x ^ 2 ≤ A ^ 2 + μ * B ^ 2) : x ≤ A / Real.sqrt μ + B := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have h1 : x ^ 2 ≤ (A / Real.sqrt μ) ^ 2 + B ^ 2 := by
    rw [div_pow, hs2, div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]
    linarith
  have h2 : x ^ 2 ≤ (A / Real.sqrt μ + B) ^ 2 := by
    have := mul_nonneg (div_nonneg hA hs.le) hB
    nlinarith
  exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h2

/-- **Clean step, final form.** Under the hypotheses of `clean_step`, without the size
condition and with `η > 0`: the new tip satisfies `-Z_{m+3}(c) ≤ κ V/√μ + C w₀` with
`C = (1 + 1/(η √μ)) e^{Ξ/√μ}`. -/
theorem clean_step_bound {μ b c κ L η ρ Ξ ρc V D₀ w₀ : ℝ} (hμ : 0 < μ) (hbc : b < c)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc b c, 0 ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico b c, Z t (m + 2) < 0)
    (hvc : Z c (m + 2) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) (hD0 : Z b m = D₀)
    (hw0 : Z b (m + 3) = -w₀)
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hρc : 0 ≤ ρc)
    (hD0c : D₀ ≤ ρc * Real.sqrt μ * V)
    (hpar : (ρc + μ * L) ^ 2 ≤
      ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * Real.sqrt μ * η ^ 2 * Ξ)) :
    -(Z c (m + 3)) ≤ κ * V / Real.sqrt μ +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * w₀ := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hκ : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκL
  have hbc' : b ≤ c := hbc.le
  have hcmem : c ∈ Icc b c := right_mem_Icc.2 hbc'
  have hbmem : b ∈ Icc b c := left_mem_Icc.2 hbc'
  have hVpos : 0 < V := by have := hv b (left_mem_Ico.2 hbc); linarith
  have hw0n : 0 ≤ w₀ := by have := hw b hbmem; linarith
  have hx0 : 0 ≤ -(Z c (m + 3)) := by linarith [hw c hcmem]
  have hΞ0 : 0 ≤ Ξ := by
    by_contra h0
    push_neg at h0
    have : (1 - ρ) * Ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le
    linarith [Real.pi_pos]
  have he1 : 1 ≤ Real.exp (Ξ / Real.sqrt μ) := Real.one_le_exp (div_nonneg hΞ0 hs.le)
  have hC : 0 ≤ 1 / (η * Real.sqrt μ) * Real.exp (Ξ / Real.sqrt μ) * w₀ := by positivity
  by_cases hbig : w₀ * Real.exp (Ξ / Real.sqrt μ) ≤ η * V
  · have h := clean_step hμ hbc hZ hE hD hP hv hvc hw hP0 hV hD0 hw0 hκ1 hκL hρ hρ1 hΞ hρc
      hD0c hpar hbig
    have h' : μ * (-(Z c (m + 3))) ^ 2 ≤ (κ * V) ^ 2 + μ * (w₀ * Real.exp (Ξ / Real.sqrt μ)) ^ 2 := by
      have e1 : (-(Z c (m + 3))) ^ 2 = Z c (m + 3) ^ 2 := by ring
      have e2 : (κ * V) ^ 2 = κ ^ 2 * V ^ 2 := by ring
      rw [e1, e2]
      exact h
    have hx := le_of_mu_sq hμ hx0 (by positivity) (by positivity) h'
    have e3 : (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * w₀ =
        w₀ * Real.exp (Ξ / Real.sqrt μ) + 1 / (η * Real.sqrt μ) * Real.exp (Ξ / Real.sqrt μ) * w₀ := by
      ring
    rw [e3]
    linarith
  · push_neg at hbig
    have hpe : Z c (m + 2) ^ 2 + μ * Z c (m + 3) ^ 2 ≤ Z b (m + 2) ^ 2 + μ * Z b (m + 3) ^ 2 :=
      pair_energy hbc' hZ (k := m + 1) hP hw
    rw [hV, hw0] at hpe
    have h' : μ * (-(Z c (m + 3))) ^ 2 ≤ V ^ 2 + μ * w₀ ^ 2 := by
      have e1 : (-(Z c (m + 3))) ^ 2 = Z c (m + 3) ^ 2 := by ring
      have e2 : (-V) ^ 2 = V ^ 2 := by ring
      have e3 : (-w₀) ^ 2 = w₀ ^ 2 := by ring
      rw [e2, e3] at hpe
      rw [e1]
      nlinarith [sq_nonneg (Z c (m + 2))]
    have hx := le_of_mu_sq hμ hx0 hVpos.le hw0n h'
    have hV' : V / Real.sqrt μ ≤ 1 / (η * Real.sqrt μ) * Real.exp (Ξ / Real.sqrt μ) * w₀ := by
      have e : 1 / (η * Real.sqrt μ) * Real.exp (Ξ / Real.sqrt μ) * w₀ =
          (w₀ * Real.exp (Ξ / Real.sqrt μ) / η) / Real.sqrt μ := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hs.le
      rw [le_div_iff₀ hη]
      linarith
    have hw1 : w₀ ≤ Real.exp (Ξ / Real.sqrt μ) * w₀ := by nlinarith
    have hκV : 0 ≤ κ * V / Real.sqrt μ := by positivity
    have e3 : (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * w₀ =
        Real.exp (Ξ / Real.sqrt μ) * w₀ + 1 / (η * Real.sqrt μ) * Real.exp (Ξ / Real.sqrt μ) * w₀ := by
      ring
    rw [e3]
    linarith

/-- Algebra used in `two_step`. -/
lemma two_step_alg {μ s κ x y : ℝ} (hs : 0 < s) (hμs : μ = s * s) :
    κ * (x / s + y) / s = κ / μ * x + κ / s * y := by
  subst hμs
  field_simp

/-- **Two steps.** A tip phase on `[a,b]` (wake `Z_{m+1} ≥ 0`, tip `Z_{m+2}`, ignition
`Z_{m+3} ≤ 0`) that ends with the flip of `Z_{m+2}` at `b`, followed by a clean phase on `[b,c]`
(site behind `Z_m ≥ 0`, older wake `Z_{m+1}`, wake `Z_{m+2}`, tip `Z_{m+3}`, ignition `Z_{m+4}`).
Then the tip after the two phases is at most `κ/μ` times the tip before them, plus fuel terms:
`-Z_{m+4}(c) ≤ (κ/μ) v₁ + (κ/√μ) u₁ + C w₀`, with `v₁ = -Z_{m+2}(a)`, `u₁ = -Z_{m+3}(a)`,
`w₀ = -Z_{m+4}(b)`. For `κ < μ` this is a contraction. -/
theorem two_step {μ a b c κ L η ρ Ξ ρc : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hbc : b < c)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F μ (Z t)) (Icc a c) t) {m : ℕ}
    (h1P : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (h1w : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0)
    (h1v : Z a (m + 2) ≤ 0) (hflip : Z b (m + 2) = 0)
    (hE : ∀ t ∈ Icc b c, 0 ≤ Z t m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1))
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (hv : ∀ t ∈ Ico b c, Z t (m + 3) < 0)
    (hvc : Z c (m + 3) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hρc : 0 ≤ ρc)
    (hD0c : Z b (m + 1) ≤ ρc * Real.sqrt μ * -(Z b (m + 3)))
    (hpar : (ρc + μ * L) ^ 2 ≤
      ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * Real.sqrt μ * η ^ 2 * Ξ)) :
    -(Z c (m + 4)) ≤ κ / μ * -(Z a (m + 2)) + κ / Real.sqrt μ * -(Z a (m + 3)) +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * -(Z b (m + 4)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hκ : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκL
  have hZ1 := sol_restrict hZ le_rfl hbc.le
  have hZ2 := sol_restrict hZ hab le_rfl
  have hstep := clean_step_bound hμ hbc hZ2 (m := m + 1) (V := -(Z b (m + 3)))
    (D₀ := Z b (m + 1)) (w₀ := -(Z b (m + 4))) (fun t ht => hE t ht) hD hP hv hvc hw hflip
    (neg_neg _).symm rfl (neg_neg _).symm hκ1 hκL hη hρ hρ1 hΞ hρc hD0c hpar
  have hpe : Z b (m + 2) ^ 2 + μ * Z b (m + 3) ^ 2 ≤ Z a (m + 2) ^ 2 + μ * Z a (m + 3) ^ 2 :=
    pair_energy hab hZ1 (k := m + 1) h1P h1w
  rw [hflip] at hpe
  have hv1 : 0 ≤ -(Z a (m + 2)) := by linarith
  have hu1 : 0 ≤ -(Z a (m + 3)) := by linarith [h1w a (left_mem_Icc.2 hab)]
  have hV0 : 0 ≤ -(Z b (m + 3)) := by
    linarith [hv b (left_mem_Ico.2 hbc)]
  have hpe' : μ * (-(Z b (m + 3))) ^ 2 ≤ (-(Z a (m + 2))) ^ 2 + μ * (-(Z a (m + 3))) ^ 2 := by
    have e1 : (-(Z b (m + 3))) ^ 2 = Z b (m + 3) ^ 2 := by ring
    have e2 : (-(Z a (m + 2))) ^ 2 = Z a (m + 2) ^ 2 := by ring
    have e3 : (-(Z a (m + 3))) ^ 2 = Z a (m + 3) ^ 2 := by ring
    rw [e1, e2, e3]
    nlinarith
  have hV := le_of_mu_sq hμ hV0 hv1 hu1 hpe'
  have h1 : κ * -(Z b (m + 3)) / Real.sqrt μ ≤
      κ * (-(Z a (m + 2)) / Real.sqrt μ + -(Z a (m + 3))) / Real.sqrt μ := by
    apply div_le_div_of_nonneg_right _ hs.le
    exact mul_le_mul_of_nonneg_left hV hκ.le
  have e := two_step_alg (κ := κ) (x := -(Z a (m + 2))) (y := -(Z a (m + 3))) hs
    (Real.mul_self_sqrt hμ.le).symm
  linarith

/-- **A strongly blocked step is followed by a contraction.** As `two_step`, but instead of
assuming that the second phase is clean, assume that during the first phase the older wake
`Z_m` stays at least `q`, and that the first phase starts at a flip (`Z_{m+1}(a) = 0`). By
`wake_le` the second phase starts with older wake `≤ μ v₁²/q`; either this is clean, or the
second tip is so small that the energy cap alone suffices. -/
theorem blocked_then_clean {μ a b c q κ L η ρ Ξ ρc : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    (hbc : b < c) (hq : 0 < q) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F μ (Z t)) (Icc a c) t) {m : ℕ}
    (h1E : ∀ t ∈ Icc a b, q ≤ Z t m) (h1P : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1))
    (h1P0 : Z a (m + 1) = 0) (h1v : ∀ t ∈ Icc a b, Z t (m + 2) ≤ 0)
    (h1w : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0) (hflip : Z b (m + 2) = 0)
    (hE : ∀ t ∈ Icc b c, 0 ≤ Z t m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1))
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (hv : ∀ t ∈ Ico b c, Z t (m + 3) < 0)
    (hvc : Z c (m + 3) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hρc : 0 < ρc)
    (hpar : (ρc + μ * L) ^ 2 ≤
      ρ ^ 2 * (1 - 2 * ρc * L - μ * L ^ 2 - 2 * Real.sqrt μ * η ^ 2 * Ξ)) :
    -(Z c (m + 4)) ≤ max (κ / μ * -(Z a (m + 2)) + κ / Real.sqrt μ * -(Z a (m + 3)))
        ((-(Z a (m + 2))) ^ 2 / (q * ρc)) +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * -(Z b (m + 4)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hμ0 : 0 ≤ μ := hμ.le
  have hZ1 := sol_restrict hZ le_rfl hbc.le
  have hZ2 := sol_restrict hZ hab le_rfl
  have hamem : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbmem : b ∈ Icc a b := right_mem_Icc.2 hab
  have hv1 : 0 ≤ -(Z a (m + 2)) := by linarith [h1v a hamem]
  -- the tip of the first phase stays below its initial size
  have hV1 : ∀ t ∈ Icc a b, Z t (m + 2) ^ 2 ≤ (-(Z a (m + 2))) ^ 2 := by
    intro t ht
    have h1 := tip_antitone hμ0 hZ1 h1P h1v hamem ht ht.1
    have h0 : 0 ≤ -(Z t (m + 2)) := by linarith [h1v t ht]
    have e : Z t (m + 2) ^ 2 = (-(Z t (m + 2))) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ h0 h1 2
  -- the wake left by the first phase is small
  have hwake := wake_le hμ0 hq hZ1 (m := m + 1) (fun t ht => by rw [prev_succ]; exact h1E t ht)
    h1P hV1 b hbmem
  rw [h1P0, zero_mul, zero_add] at hwake
  have hbc' : b ∈ Icc b c := left_mem_Icc.2 hbc.le
  have hw0 : 0 ≤ -(Z b (m + 4)) := by linarith [hw b hbc']
  have hV0 : 0 < -(Z b (m + 3)) := by linarith [hv b (left_mem_Ico.2 hbc)]
  have hΞ0 : 0 ≤ Ξ := by
    by_contra h0
    push_neg at h0
    have : (1 - ρ) * Ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0.le
    linarith [Real.pi_pos]
  have he : 1 ≤ Real.exp (Ξ / Real.sqrt μ) := Real.one_le_exp (div_nonneg hΞ0 hs.le)
  have hC1 : 1 ≤ (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) := by
    have h0 : 0 ≤ 1 / (η * Real.sqrt μ) := by positivity
    exact one_le_mul_of_one_le_of_one_le (by linarith) he
  by_cases hcl : μ * (-(Z a (m + 2))) ^ 2 / q ≤ ρc * Real.sqrt μ * -(Z b (m + 3))
  · have h := two_step hμ hab hbc hZ h1P h1w (h1v a hamem) hflip hE hD hP hv hvc hw hκ1 hκL hη
      hρ hρ1 hΞ hρc.le (hwake.trans hcl) hpar
    have := le_max_left (κ / μ * -(Z a (m + 2)) + κ / Real.sqrt μ * -(Z a (m + 3)))
      ((-(Z a (m + 2))) ^ 2 / (q * ρc))
    linarith
  · push_neg at hcl
    -- the second tip is small: `V < √μ v₁² / (q ρc)`
    have hVsmall : -(Z b (m + 3)) / Real.sqrt μ ≤ (-(Z a (m + 2))) ^ 2 / (q * ρc) := by
      rw [div_le_div_iff₀ hs (mul_pos hq hρc)]
      rw [lt_div_iff₀ hq] at hcl
      have hμs : μ = Real.sqrt μ * Real.sqrt μ := (Real.mul_self_sqrt hμ.le).symm
      have h2 : Real.sqrt μ * (-(Z b (m + 3)) * (q * ρc)) ≤
          Real.sqrt μ * ((-(Z a (m + 2))) ^ 2 * Real.sqrt μ) := by
        have e1 : Real.sqrt μ * (-(Z b (m + 3)) * (q * ρc)) =
            ρc * Real.sqrt μ * -(Z b (m + 3)) * q := by ring
        have e2 : Real.sqrt μ * ((-(Z a (m + 2))) ^ 2 * Real.sqrt μ) =
            (Real.sqrt μ * Real.sqrt μ) * (-(Z a (m + 2))) ^ 2 := by ring
        rw [e1, e2, ← hμs]
        exact hcl.le
      exact le_of_mul_le_mul_left h2 hs
    have hpe : Z c (m + 3) ^ 2 + μ * Z c (m + 4) ^ 2 ≤ Z b (m + 3) ^ 2 + μ * Z b (m + 4) ^ 2 :=
      pair_energy hbc.le hZ2 (k := m + 2) hP hw
    have hx0 : 0 ≤ -(Z c (m + 4)) := by linarith [hw c (right_mem_Icc.2 hbc.le)]
    have h' : μ * (-(Z c (m + 4))) ^ 2 ≤ (-(Z b (m + 3))) ^ 2 + μ * (-(Z b (m + 4))) ^ 2 := by
      have e1 : (-(Z c (m + 4))) ^ 2 = Z c (m + 4) ^ 2 := by ring
      have e2 : (-(Z b (m + 3))) ^ 2 = Z b (m + 3) ^ 2 := by ring
      have e3 : (-(Z b (m + 4))) ^ 2 = Z b (m + 4) ^ 2 := by ring
      rw [e1, e2, e3]
      nlinarith [sq_nonneg (Z c (m + 3))]
    have hx := le_of_mu_sq hμ hx0 hV0.le hw0 h'
    have h2 := le_max_right (κ / μ * -(Z a (m + 2)) + κ / Real.sqrt μ * -(Z a (m + 3)))
      ((-(Z a (m + 2))) ^ 2 / (q * ρc))
    have h3 : -(Z b (m + 4)) ≤ (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) *
        -(Z b (m + 4)) := le_mul_of_one_le_left hw0 hC1
    linarith

/-! ### The instance `μ = 1/4`

Parameters: `κ = 1/5`, `L = 33/20`, `ρ_c = η = 1/100`, `ρ = 4/5`, `Ξ = 10`. Then `κ/μ = 4/5`,
`κ/√μ = 2/5`, `(1 + 1/(η √μ)) e^{Ξ/√μ} = 201 e^{20}`. -/

lemma sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma exp_neg_33_20_le : Real.exp (-(33 / 20)) ≤ 1 / 5 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 33 / 80 by norm_num)
  have h2 : Real.exp (33 / 20) = Real.exp (33 / 80) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : (5 : ℝ) ≤ Real.exp (33 / 20) := by
    rw [h2]
    have h0 : (0 : ℝ) ≤ 1 + 33 / 80 + (33 / 80) ^ 2 / 2 := by norm_num
    calc (5 : ℝ) ≤ (1 + 33 / 80 + (33 / 80) ^ 2 / 2) ^ 4 := by norm_num
      _ ≤ Real.exp (33 / 80) ^ 4 := pow_le_pow_left₀ h0 h1 4
  calc Real.exp (-(33 / 20)) = (Real.exp (33 / 20))⁻¹ := Real.exp_neg _
    _ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    _ = 1 / 5 := by norm_num

lemma quarter_constants :
    (1 / 5 : ℝ) / (1 / 4) = 4 / 5 ∧ (1 / 5 : ℝ) / (1 / 2) = 2 / 5 ∧
      (1 + 1 / ((1 / 100 : ℝ) * (1 / 2))) * Real.exp (10 / (1 / 2)) = 201 * Real.exp 20 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Two steps, `μ = 1/4`.** If the second phase starts with older wake at most `1/200` of its
tip, then `-Z_{m+4}(c) ≤ (4/5) v₁ + (2/5) u₁ + 201 e^{20} w₀`. -/
theorem two_step_quarter {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F (1 / 4) (Z t)) (Icc a c) t) {m : ℕ}
    (h1P : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (h1w : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0)
    (h1v : Z a (m + 2) ≤ 0) (hflip : Z b (m + 2) = 0)
    (hE : ∀ t ∈ Icc b c, 0 ≤ Z t m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1))
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (hv : ∀ t ∈ Ico b c, Z t (m + 3) < 0)
    (hvc : Z c (m + 3) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hD0c : Z b (m + 1) ≤ 1 / 200 * -(Z b (m + 3))) :
    -(Z c (m + 4)) ≤ 4 / 5 * -(Z a (m + 2)) + 2 / 5 * -(Z a (m + 3)) +
      201 * Real.exp 20 * -(Z b (m + 4)) := by
  have hs := sqrt_quarter
  have h := two_step (μ := 1 / 4) (κ := 1 / 5) (L := 33 / 20) (η := 1 / 100) (ρ := 4 / 5)
    (Ξ := 10) (ρc := 1 / 100) (by norm_num) hab hbc hZ h1P h1w h1v hflip hE hD hP hv hvc hw
    (by norm_num) exp_neg_33_20_le (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.pi_le_four]) (by norm_num) (by rw [hs]; linarith) (by rw [hs]; norm_num)
  obtain ⟨e1, e2, e3⟩ := quarter_constants
  rw [hs, e1, e2, e3] at h
  exact h

/-- **A strongly blocked step, `μ = 1/4`.** If during a tip phase that starts at a flip the
older wake stays at least `q ≥ 125 v₁`, then after the next phase, whatever its older wake,
`-Z_{m+4}(c) ≤ (4/5) v₁ + (2/5) u₁ + 201 e^{20} w₀`. -/
theorem blocked_then_clean_quarter {a b c q : ℝ} (hab : a ≤ b) (hbc : b < c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F (1 / 4) (Z t)) (Icc a c) t) {m : ℕ}
    (h1E : ∀ t ∈ Icc a b, q ≤ Z t m) (h1P : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1))
    (h1P0 : Z a (m + 1) = 0) (h1v : ∀ t ∈ Icc a b, Z t (m + 2) ≤ 0)
    (h1w : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0) (hflip : Z b (m + 2) = 0)
    (hE : ∀ t ∈ Icc b c, 0 ≤ Z t m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1))
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (hv : ∀ t ∈ Ico b c, Z t (m + 3) < 0)
    (hvc : Z c (m + 3) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hq0 : 0 < q) (hq : 125 * -(Z a (m + 2)) ≤ q) :
    -(Z c (m + 4)) ≤ 4 / 5 * -(Z a (m + 2)) + 2 / 5 * -(Z a (m + 3)) +
      201 * Real.exp 20 * -(Z b (m + 4)) := by
  have hs := sqrt_quarter
  have hamem : a ∈ Icc a b := left_mem_Icc.2 hab
  have hv1 : 0 ≤ -(Z a (m + 2)) := by linarith [h1v a hamem]
  have hu1 : 0 ≤ -(Z a (m + 3)) := by linarith [h1w a hamem]
  have h := blocked_then_clean (μ := 1 / 4) (κ := 1 / 5) (L := 33 / 20) (η := 1 / 100)
    (ρ := 4 / 5) (Ξ := 10) (ρc := 1 / 100) (by norm_num) hab hbc hq0 hZ h1E h1P h1P0 h1v h1w
    hflip hE hD hP hv hvc hw (by norm_num) exp_neg_33_20_le (by norm_num) (by norm_num)
    (by norm_num) (by linarith [Real.pi_le_four]) (by norm_num) (by rw [hs]; norm_num)
  obtain ⟨e1, e2, e3⟩ := quarter_constants
  rw [hs, e1, e2, e3] at h
  have hmax : (-(Z a (m + 2))) ^ 2 / (q * (1 / 100)) ≤
      4 / 5 * -(Z a (m + 2)) + 2 / 5 * -(Z a (m + 3)) := by
    rw [div_le_iff₀ (mul_pos hq0 (by norm_num))]
    nlinarith [mul_nonneg hv1 (sub_nonneg.2 hq), mul_nonneg hu1 hq0.le]
  have := max_le le_rfl hmax
  linarith

end Obukhov
