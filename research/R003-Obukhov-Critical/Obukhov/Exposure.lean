import Obukhov.Lyapunov
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Angle bounds for one step of a front

A *tip phase* of the site `k+1` is a time interval on which its left neighbour (the *wake*)
`Z_k` is nonnegative and `Z_{k+1}` itself (the *tip*) is negative; it ends when the tip flips.
During a tip phase the site ahead, `Z_{k+2}` (the *ignition site*), grows at rate `|Z_{k+1}|`,
so its growth factor is `exp ∫ |Z_{k+1}|`.

Main results.
* `tip_exposure`: `√μ ∫ |Z_{k+1}| ≤ π/2 + ½ ∫ (Z_{k-1})⁺` over a tip phase, whatever the tip
  amplitude. Proof: the angle `θ = arctan(Z_k / (√μ |Z_{k+1}|))` satisfies
  `θ' ≥ √μ |Z_{k+1}| - ½ (Z_{k-1})⁺` and stays below `π/2` (`tip_angle`).
* `tip_exposure_zero`, `tip_exposure_sharp`: without an older wake the bound is `π/(2√μ)`, and
  this constant is optimal (explicit solution `√μ tanh(√μ t)`, `-sech(√μ t)`).
* `pair_exposure`: while also `Z_{k+2} < 0`,
  `√μ ∫ |Z_{k+2}| ≤ π/2 + (μ/2) ∫ Z_{k+3}² / |Z_{k+2}|` (angle `arctan(√μ |Z_{k+2}| / |Z_{k+1}|)`).
* `ignition_growth` (one-step amplitude bound): over a tip phase
  `|Z_{k+2}(b)| ≤ |Z_{k+2}(a)| exp((π/2 + ½ ∫ (Z_{k-1})⁺)/√μ)`.
* `front_growth` (two steps): the site two ahead of the tip grows, until it becomes the tip and
  that tip flips, by at most `exp(π/√μ)` times two correction factors (older wake, forward leak).
* `pair_energy`: during a tip phase `Z_{k+1}² + μ Z_{k+2}²` is nonincreasing, so one step can
  amplify the front by at most `1/√μ` beyond its pre-ignited neighbour.

The correction integrals (older wake `∫ (Z_{k-1})⁺`, forward leak `∫ Z_{k+3}²/|Z_{k+2}|`) are not
bounded a priori here.
-/

open Set
open scoped Real

noncomputable section
namespace Obukhov

/-- Algebraic heart of the tip-angle estimate. -/
lemma tip_angle_alg {s μ p V d w : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = μ) (hp : 0 ≤ p) (hV : 0 < V) :
    s * V - max d 0 / 2 - 1 / (1 + (p / (s * V)) ^ 2) *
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
  have h1 : 0 ≤ (max d 0 - d) * (s * p * V) :=
    mul_nonneg (sub_nonneg.2 (le_max_left _ _)) (by positivity)
  have h2 : 0 ≤ max d 0 * (s * V - p) ^ 2 := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have h3 : 0 ≤ s ^ 3 * p * w ^ 2 := by positivity
  nlinarith [h1, h2, h3]

/-- Algebraic heart of the pair-angle estimate. -/
lemma pair_angle_alg {s μ P u v n : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = μ) (hP : 0 ≤ P) (hu : 0 < u)
    (hv : 0 < v) :
    s * u - μ / 2 * (n ^ 2 / u) - 1 / (1 + (s * u / v) ^ 2) *
      ((s * (-(μ * n ^ 2) + v * u) * v - s * u * (-(μ * u ^ 2) - P * v)) / v ^ 2) ≤ 0 := by
  subst hs2
  have hQ : 0 < v ^ 2 + s ^ 2 * u ^ 2 := by positivity
  set L := n ^ 2 / u with hL
  have hL0 : 0 ≤ L := by positivity
  have hn : n ^ 2 = L * u := by rw [hL]; field_simp
  have e : 1 / (1 + (s * u / v) ^ 2) *
      ((s * (-(s ^ 2 * n ^ 2) + v * u) * v - s * u * (-(s ^ 2 * u ^ 2) - P * v)) / v ^ 2)
      = (s * u * (v ^ 2 + s ^ 2 * u ^ 2) - s ^ 3 * n ^ 2 * v + s * P * u * v)
          / (v ^ 2 + s ^ 2 * u ^ 2) := by
    field_simp
    ring
  rw [e, sub_nonpos, le_div_iff₀ hQ, hn]
  have h1 : 0 ≤ L * (v - s * u) ^ 2 := mul_nonneg hL0 (sq_nonneg _)
  have h2 : 0 ≤ s * P * u * v := by positivity
  nlinarith [h1, h2, mul_nonneg (mul_nonneg hs.le hs.le) h1]


/-- **Tip angle, closed interval.** Scalar form: `P` is the wake, `v > 0` the tip amplitude,
`D` the older wake, `w` the ignition site, `X' = v`, `W' = D⁺`. -/
theorem tip_angle_closed {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {P v D w X W : ℝ → ℝ}
    (hPc : ContinuousOn P (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hXc : ContinuousOn X (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt P (μ * v t ^ 2 - D t * P t) (Ici t) t)
    (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (-(μ * w t ^ 2) - P t * v t) (Ici t) t)
    (hX' : ∀ t ∈ Ico a b, HasDerivWithinAt X (v t) (Ici t) t)
    (hW' : ∀ t ∈ Ico a b, HasDerivWithinAt W (max (D t) 0) (Ici t) t)
    (hP0 : ∀ t ∈ Icc a b, 0 ≤ P t) (hv0 : ∀ t ∈ Icc a b, 0 < v t) :
    Real.sqrt μ * (X b - X a) ≤
      π / 2 - Real.arctan (P a / (Real.sqrt μ * v a)) + (W b - W a) / 2 := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  set s := Real.sqrt μ with hs_def
  set h : ℝ → ℝ := fun t => s * X t - W t / 2 - Real.arctan (P t / (s * v t)) with hh_def
  have hθc : ContinuousOn (fun t => Real.arctan (P t / (s * v t))) (Icc a b) := by
    have : ContinuousOn (fun t => P t / (s * v t)) (Icc a b) :=
      hPc.div (continuousOn_const.mul hvc) (fun t ht => (mul_pos hs (hv0 t ht)).ne')
    exact Real.continuous_arctan.comp_continuousOn this
  have hhc : ContinuousOn h (Icc a b) :=
    ((continuousOn_const.mul hXc).sub (hWc.div_const 2)).sub hθc
  have hh' : ∀ t ∈ Ico a b, HasDerivWithinAt h
      (s * v t - max (D t) 0 / 2 - 1 / (1 + (P t / (s * v t)) ^ 2) *
        (((μ * v t ^ 2 - D t * P t) * (s * v t) - P t * (s * (-(μ * w t ^ 2) - P t * v t)))
          / (s * v t) ^ 2)) (Ici t) t := by
    intro t ht
    have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hq := (hv' t ht).const_mul s
    have hρ := (hP' t ht).div hq (mul_pos hs (hv0 t htc)).ne'
    have hθ' := (Real.hasDerivAt_arctan (P t / (s * v t))).comp_hasDerivWithinAt t hρ
    exact (((hX' t ht).const_mul s).sub ((hW' t ht).div_const 2)).sub hθ'
  have key := image_le_of_deriv_right_le_deriv_boundary hhc hh'
    (B := fun _ => h a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
      exact tip_angle_alg hs hs2 (hP0 t htc) (hv0 t htc))
  have hb := key (right_mem_Icc.2 hab)
  have hlt := Real.arctan_lt_pi_div_two (P b / (s * v b))
  simp only [hh_def] at hb
  linarith

/-- **Tip angle.** As `tip_angle_closed`, but the tip need only be negative on `[a,b)`:
the right endpoint may be the flip time. -/
theorem tip_angle {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {P v D w X W : ℝ → ℝ}
    (hPc : ContinuousOn P (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hXc : ContinuousOn X (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt P (μ * v t ^ 2 - D t * P t) (Ici t) t)
    (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (-(μ * w t ^ 2) - P t * v t) (Ici t) t)
    (hX' : ∀ t ∈ Ico a b, HasDerivWithinAt X (v t) (Ici t) t)
    (hW' : ∀ t ∈ Ico a b, HasDerivWithinAt W (max (D t) 0) (Ici t) t)
    (hP0 : ∀ t ∈ Icc a b, 0 ≤ P t) (hv0 : ∀ t ∈ Ico a b, 0 < v t) :
    Real.sqrt μ * (X b - X a) ≤
      π / 2 - Real.arctan (P a / (Real.sqrt μ * v a)) + (W b - W a) / 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have := Real.arctan_lt_pi_div_two (P a / (Real.sqrt μ * v a))
    simp only [sub_self, mul_zero, zero_div, add_zero]
    linarith
  -- the closed estimate on every `[a,t]`, `t < b`
  have hcl : ∀ t ∈ Ico a b, Real.sqrt μ * (X t - X a) - (W t - W a) / 2 ≤
      π / 2 - Real.arctan (P a / (Real.sqrt μ * v a)) := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    have hsub' : Ico a t ⊆ Ico a b := Ico_subset_Ico_right ht.2.le
    have hsub'' : Icc a t ⊆ Ico a b := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    have := tip_angle_closed hμ ht.1 (hPc.mono hsub) (hvc.mono hsub) (hXc.mono hsub)
      (hWc.mono hsub) (fun x hx => hP' x (hsub' hx)) (fun x hx => hv' x (hsub' hx))
      (fun x hx => hX' x (hsub' hx)) (fun x hx => hW' x (hsub' hx))
      (fun x hx => hP0 x (hsub hx)) (fun x hx => hv0 x (hsub'' hx))
    linarith
  have hgc : ContinuousOn (fun t => Real.sqrt μ * (X t - X a) - (W t - W a) / 2) (Icc a b) :=
    (continuousOn_const.mul (hXc.sub continuousOn_const)).sub
      ((hWc.sub continuousOn_const).div_const 2)
  have hmem : b ∈ closure (Ico a b) := by
    rw [closure_Ico hlt.ne]; exact right_mem_Icc.2 hab
  have := ContinuousWithinAt.closure_le (f := fun t => Real.sqrt μ * (X t - X a) - (W t - W a) / 2)
    (g := fun _ => π / 2 - Real.arctan (P a / (Real.sqrt μ * v a))) hmem
    ((hgc b (right_mem_Icc.2 hab)).mono Ico_subset_Icc_self) continuousWithinAt_const hcl
  simp only at this
  linarith


/-- **Pair angle, closed interval.** Scalar form: `v > 0` the tip, `u > 0` the ignition site,
`P ≥ 0` the wake, `n` the site after the ignition site, `Y' = u`, `Lk' = n² / u`. -/
theorem pair_angle_closed {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {P v u n Y Lk : ℝ → ℝ}
    (hvc : ContinuousOn v (Icc a b)) (huc : ContinuousOn u (Icc a b))
    (hYc : ContinuousOn Y (Icc a b)) (hLc : ContinuousOn Lk (Icc a b))
    (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (-(μ * u t ^ 2) - P t * v t) (Ici t) t)
    (hu' : ∀ t ∈ Ico a b, HasDerivWithinAt u (-(μ * n t ^ 2) + v t * u t) (Ici t) t)
    (hY' : ∀ t ∈ Ico a b, HasDerivWithinAt Y (u t) (Ici t) t)
    (hL' : ∀ t ∈ Ico a b, HasDerivWithinAt Lk (n t ^ 2 / u t) (Ici t) t)
    (hP0 : ∀ t ∈ Ico a b, 0 ≤ P t) (hv0 : ∀ t ∈ Icc a b, 0 < v t)
    (hu0 : ∀ t ∈ Icc a b, 0 < u t) :
    Real.sqrt μ * (Y b - Y a) ≤
      π / 2 - Real.arctan (Real.sqrt μ * u a / v a) + μ / 2 * (Lk b - Lk a) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  set s := Real.sqrt μ with hs_def
  set h : ℝ → ℝ := fun t => s * Y t - μ / 2 * Lk t - Real.arctan (s * u t / v t) with hh_def
  have hφc : ContinuousOn (fun t => Real.arctan (s * u t / v t)) (Icc a b) := by
    have : ContinuousOn (fun t => s * u t / v t) (Icc a b) :=
      (continuousOn_const.mul huc).div hvc (fun t ht => (hv0 t ht).ne')
    exact Real.continuous_arctan.comp_continuousOn this
  have hhc : ContinuousOn h (Icc a b) :=
    ((continuousOn_const.mul hYc).sub (continuousOn_const.mul hLc)).sub hφc
  have hh' : ∀ t ∈ Ico a b, HasDerivWithinAt h
      (s * u t - μ / 2 * (n t ^ 2 / u t) - 1 / (1 + (s * u t / v t) ^ 2) *
        ((s * (-(μ * n t ^ 2) + v t * u t) * v t - s * u t * (-(μ * u t ^ 2) - P t * v t))
          / v t ^ 2)) (Ici t) t := by
    intro t ht
    have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hρ := ((hu' t ht).const_mul s).div (hv' t ht) (hv0 t htc).ne'
    have hφ' := (Real.hasDerivAt_arctan (s * u t / v t)).comp_hasDerivWithinAt t hρ
    exact (((hY' t ht).const_mul s).sub ((hL' t ht).const_mul (μ / 2))).sub hφ'
  have key := image_le_of_deriv_right_le_deriv_boundary hhc hh'
    (B := fun _ => h a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
      exact pair_angle_alg hs hs2 (hP0 t ht) (hu0 t htc) (hv0 t htc))
  have hb := key (right_mem_Icc.2 hab)
  have hlt := Real.arctan_lt_pi_div_two (s * u b / v b)
  simp only [hh_def] at hb
  linarith

/-- **Pair angle.** As `pair_angle_closed`, but the tip need only be negative on `[a,b)`. -/
theorem pair_angle {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {P v u n Y Lk : ℝ → ℝ}
    (hvc : ContinuousOn v (Icc a b)) (huc : ContinuousOn u (Icc a b))
    (hYc : ContinuousOn Y (Icc a b)) (hLc : ContinuousOn Lk (Icc a b))
    (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (-(μ * u t ^ 2) - P t * v t) (Ici t) t)
    (hu' : ∀ t ∈ Ico a b, HasDerivWithinAt u (-(μ * n t ^ 2) + v t * u t) (Ici t) t)
    (hY' : ∀ t ∈ Ico a b, HasDerivWithinAt Y (u t) (Ici t) t)
    (hL' : ∀ t ∈ Ico a b, HasDerivWithinAt Lk (n t ^ 2 / u t) (Ici t) t)
    (hP0 : ∀ t ∈ Ico a b, 0 ≤ P t) (hv0 : ∀ t ∈ Ico a b, 0 < v t)
    (hu0 : ∀ t ∈ Ico a b, 0 < u t) :
    Real.sqrt μ * (Y b - Y a) ≤
      π / 2 - Real.arctan (Real.sqrt μ * u a / v a) + μ / 2 * (Lk b - Lk a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have := Real.arctan_lt_pi_div_two (Real.sqrt μ * u a / v a)
    simp only [sub_self, mul_zero, add_zero]
    linarith
  have hcl : ∀ t ∈ Ico a b, Real.sqrt μ * (Y t - Y a) - μ / 2 * (Lk t - Lk a) ≤
      π / 2 - Real.arctan (Real.sqrt μ * u a / v a) := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    have hsub' : Ico a t ⊆ Ico a b := Ico_subset_Ico_right ht.2.le
    have hsub'' : Icc a t ⊆ Ico a b := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    have := pair_angle_closed hμ ht.1 (hvc.mono hsub) (huc.mono hsub) (hYc.mono hsub)
      (hLc.mono hsub) (fun x hx => hv' x (hsub' hx)) (fun x hx => hu' x (hsub' hx))
      (fun x hx => hY' x (hsub' hx)) (fun x hx => hL' x (hsub' hx))
      (fun x hx => hP0 x (hsub' hx)) (fun x hx => hv0 x (hsub'' hx))
      (fun x hx => hu0 x (hsub'' hx))
    linarith
  have hgc : ContinuousOn (fun t => Real.sqrt μ * (Y t - Y a) - μ / 2 * (Lk t - Lk a))
      (Icc a b) :=
    (continuousOn_const.mul (hYc.sub continuousOn_const)).sub
      (continuousOn_const.mul (hLc.sub continuousOn_const))
  have hmem : b ∈ closure (Ico a b) := by
    rw [closure_Ico hlt.ne]; exact right_mem_Icc.2 hab
  have := ContinuousWithinAt.closure_le
    (f := fun t => Real.sqrt μ * (Y t - Y a) - μ / 2 * (Lk t - Lk a))
    (g := fun _ => π / 2 - Real.arctan (Real.sqrt μ * u a / v a)) hmem
    ((hgc b (right_mem_Icc.2 hab)).mono Ico_subset_Icc_self) continuousWithinAt_const hcl
  simp only at this
  linarith

/-! ### From the scalar estimates to solutions of the lattice system -/

/-- A path on `[a,b]`, extended to `ℝ` by clamping time. -/
def clampPath {a b : ℝ} (hab : a ≤ b) (Z : ℝ → L2) (t : ℝ) : L2 := Z (projIcc a b hab t)

lemma clampPath_of_mem {a b : ℝ} (hab : a ≤ b) (Z : ℝ → L2) {t : ℝ} (ht : t ∈ Icc a b) :
    clampPath hab Z t = Z t := by
  simp [clampPath, projIcc_of_mem hab ht]

lemma continuous_clampPath {a b : ℝ} (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ContinuousOn Z (Icc a b)) : Continuous (clampPath hab Z) :=
  hZ.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun u => (projIcc a b hab u).2)

lemma continuous_prev_comp {c : ℝ → L2} (hc : Continuous c) (k : ℕ) :
    Continuous (fun t => prev (c t) k) := by
  cases k with
  | zero => simpa using continuous_const
  | succ k => simpa using (coord k).continuous.comp hc

lemma continuous_coord_comp {c : ℝ → L2} (hc : Continuous c) (k : ℕ) :
    Continuous (fun t => c t k) :=
  (coord k).continuous.comp hc

lemma continuous_primitive' {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    Continuous (fun u => ∫ x in a..u, g x) :=
  continuous_iff_continuousAt.2 fun t => (hg.integral_hasStrictDerivAt a t).hasDerivAt.continuousAt

lemma hasDerivWithinAt_primitive {g : ℝ → ℝ} (hg : Continuous g) (a t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun u => ∫ x in a..u, g x) (g t) s t :=
  (hg.integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt

lemma integral_clampPath {a b : ℝ} (hab : a ≤ b) (Z : ℝ → L2) (g : L2 → ℝ) :
    ∫ t in a..b, g (clampPath hab Z t) = ∫ t in a..b, g (Z t) := by
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [uIcc_of_le hab] at ht
  simp only [clampPath_of_mem hab Z ht]

/-- **Tip exposure bound.** On a time interval where the wake `Z_k` is nonnegative and the tip
`Z_{k+1}` is negative (up to, possibly, the right endpoint), the time integral of the tip
amplitude is at most `(π/2 + ½ ∫ (older wake)⁺)/√μ`, whatever the size of the tip. -/
theorem tip_exposure {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {k : ℕ}
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t k) (hv : ∀ t ∈ Ico a b, Z t (k + 1) < 0) :
    Real.sqrt μ * ∫ t in a..b, -(Z t (k + 1)) ≤
      π / 2 + (∫ t in a..b, max (prev (Z t) k) 0) / 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero, zero_div, add_zero]
    linarith [Real.pi_pos]
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have hcm : ∀ t ∈ Icc a b, clampPath hab Z t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have g1 : Continuous (fun t => -(clampPath hab Z t (k + 1))) :=
    (continuous_coord_comp hc (k + 1)).neg
  have g2 : Continuous (fun t => max (prev (clampPath hab Z t) k) 0) :=
    (continuous_prev_comp hc k).max continuous_const
  have hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt Z (F μ (Z t)) (Ici t) t := fun t ht =>
    (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have main := tip_angle hμ hab (P := fun t => Z t k) (v := fun t => -(Z t (k + 1)))
    (D := fun t => prev (Z t) k) (w := fun t => Z t (k + 2))
    (X := fun u => ∫ t in a..u, -(clampPath hab Z t (k + 1)))
    (W := fun u => ∫ t in a..u, max (prev (clampPath hab Z t) k) 0)
    ((coord k).continuous.comp_continuousOn hZc)
    (((coord (k + 1)).continuous.comp_continuousOn hZc).neg)
    (continuous_primitive' g1 a).continuousOn (continuous_primitive' g2 a).continuousOn
    (fun t ht => by
      have h1 := hasDerivWithinAt_coord (hderiv t ht) k
      convert h1 using 1
      simp only [F_apply]; ring)
    (fun t ht => by
      have h1 := (hasDerivWithinAt_coord (hderiv t ht) (k + 1)).neg
      convert h1 using 1
      simp only [F_apply, prev_succ]; ring)
    (fun t ht => (hasDerivWithinAt_primitive g1 a t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    (fun t ht => (hasDerivWithinAt_primitive g2 a t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    hP (fun t ht => neg_pos.2 (hv t ht))
  have hX := integral_clampPath hab Z (fun z => -(z (k + 1)))
  have hW := integral_clampPath hab Z (fun z => max (prev z k) 0)
  simp only [intervalIntegral.integral_same, sub_zero] at main
  simp only at hX hW
  rw [hX, hW] at main
  have harc : 0 ≤ Real.arctan (Z a k / (Real.sqrt μ * -(Z a (k + 1)))) := by
    have h1 := hP a (left_mem_Icc.2 hab)
    have h2 := hv a (left_mem_Ico.2 hlt)
    exact Real.arctan_nonneg.2 (div_nonneg h1 (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))
  linarith

/-- For the first site (no older wake), the tip exposure is at most `π/(2√μ)`. -/
theorem tip_exposure_zero {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t 0) (hv : ∀ t ∈ Ico a b, Z t 1 < 0) :
    Real.sqrt μ * ∫ t in a..b, -(Z t 1) ≤ π / 2 := by
  have h := tip_exposure hμ hab hZ (k := 0) hP hv
  simpa using h


/-- **Pair exposure bound.** While `Z_k ≥ 0` (wake), `Z_{k+1} < 0` (tip) and `Z_{k+2} < 0`
(ignition site), the time integral of the ignition amplitude is at most
`(π/2 + (μ/2) ∫ Z_{k+3}² / |Z_{k+2}|)/√μ`. -/
theorem pair_exposure {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {k : ℕ}
    (hP : ∀ t ∈ Ico a b, 0 ≤ Z t k) (hv : ∀ t ∈ Ico a b, Z t (k + 1) < 0)
    (hu : ∀ t ∈ Icc a b, Z t (k + 2) < 0) :
    Real.sqrt μ * ∫ t in a..b, -(Z t (k + 2)) ≤
      π / 2 + μ / 2 * ∫ t in a..b, Z t (k + 3) ^ 2 / -(Z t (k + 2)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    linarith [Real.pi_pos]
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have hcm : ∀ t ∈ Icc a b, clampPath hab Z t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have hneg : ∀ t, clampPath hab Z t (k + 2) < 0 := fun t =>
    hu _ (projIcc a b hab t).2
  have g1 : Continuous (fun t => -(clampPath hab Z t (k + 2))) :=
    (continuous_coord_comp hc (k + 2)).neg
  have g2 : Continuous (fun t => clampPath hab Z t (k + 3) ^ 2 / -(clampPath hab Z t (k + 2))) :=
    ((continuous_coord_comp hc (k + 3)).pow 2).div g1 (fun t => by linarith [hneg t])
  have hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt Z (F μ (Z t)) (Ici t) t := fun t ht =>
    (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have main := pair_angle hμ hab (P := fun t => Z t k) (v := fun t => -(Z t (k + 1)))
    (u := fun t => -(Z t (k + 2))) (n := fun t => Z t (k + 3))
    (Y := fun r => ∫ t in a..r, -(clampPath hab Z t (k + 2)))
    (Lk := fun r => ∫ t in a..r, clampPath hab Z t (k + 3) ^ 2 / -(clampPath hab Z t (k + 2)))
    (((coord (k + 1)).continuous.comp_continuousOn hZc).neg)
    (((coord (k + 2)).continuous.comp_continuousOn hZc).neg)
    (continuous_primitive' g1 a).continuousOn (continuous_primitive' g2 a).continuousOn
    (fun t ht => by
      have h1 := (hasDerivWithinAt_coord (hderiv t ht) (k + 1)).neg
      convert h1 using 1
      simp only [F_apply, prev_succ]; ring)
    (fun t ht => by
      have h1 := (hasDerivWithinAt_coord (hderiv t ht) (k + 2)).neg
      convert h1 using 1
      simp only [F_apply, prev_succ]; ring)
    (fun t ht => (hasDerivWithinAt_primitive g1 a t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    (fun t ht => (hasDerivWithinAt_primitive g2 a t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    hP (fun t ht => neg_pos.2 (hv t ht)) (fun t ht => neg_pos.2 (hu t (Ico_subset_Icc_self ht)))
  have hY := integral_clampPath hab Z (fun z => -(z (k + 2)))
  have hL := integral_clampPath hab Z (fun z => z (k + 3) ^ 2 / -(z (k + 2)))
  simp only [intervalIntegral.integral_same, sub_zero] at main
  simp only at hY hL
  rw [hY, hL] at main
  have harc : 0 ≤ Real.arctan (Real.sqrt μ * -(Z a (k + 2)) / -(Z a (k + 1))) := by
    have h1 := hu a (left_mem_Icc.2 hab)
    have h2 := hv a (left_mem_Ico.2 hlt)
    exact Real.arctan_nonneg.2 (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      (by linarith))
  set I1 := ∫ t in a..b, -(Z t (k + 2)) with hI1
  set I2 := ∫ t in a..b, Z t (k + 3) ^ 2 / -(Z t (k + 2)) with hI2
  set A1 := Real.arctan (Real.sqrt μ * -(Z a (k + 2)) / -(Z a (k + 1))) with hA1
  linarith

/-- Integrating-factor comparison on a general interval `[a,T]`. -/
theorem le_mul_exp_integral_Icc {y b y' : ℝ → ℝ} {a T : ℝ} (hb : Continuous b)
    (hy : ContinuousOn y (Icc a T))
    (hy' : ∀ t ∈ Ico a T, HasDerivWithinAt y (y' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a T, y' t ≤ b t * y t) :
    ∀ t ∈ Icc a T, y t ≤ y a * Real.exp (∫ s in a..t, b s) := by
  set B : ℝ → ℝ := fun t => ∫ s in a..t, b s with hBdef
  have hB : ∀ t, HasDerivAt B (b t) t := fun t =>
    (hb.integral_hasStrictDerivAt a t).hasDerivAt
  have hBc : Continuous B := continuous_iff_continuousAt.2 fun t => (hB t).continuousAt
  have hE : ∀ t, HasDerivAt (fun t => Real.exp (-B t)) (Real.exp (-B t) * (-b t)) t :=
    fun t => (hB t).neg.exp
  set g : ℝ → ℝ := fun t => y t * Real.exp (-B t) with hg
  have hgc : ContinuousOn g (Icc a T) :=
    hy.mul (Real.continuous_exp.comp (continuous_neg.comp hBc)).continuousOn
  have hg' : ∀ t ∈ Ico a T, HasDerivWithinAt g
      (y' t * Real.exp (-B t) + y t * (Real.exp (-B t) * (-b t))) (Ici t) t :=
    fun t ht => (hy' t ht).mul (hE t).hasDerivWithinAt
  have key := image_le_of_deriv_right_le_deriv_boundary (f := g) (a := a) (b := T) hgc hg'
    (B := fun _ => g a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have h1 := hle t ht
      have h2 := Real.exp_pos (-B t)
      have : y' t * Real.exp (-B t) + y t * (Real.exp (-B t) * (-b t))
          = Real.exp (-B t) * (y' t - b t * y t) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith))
  intro t ht
  have hgt := key ht
  have hB0 : B a = 0 := by simp [hBdef]
  simp only [hg, hB0, neg_zero, Real.exp_zero, mul_one] at hgt
  have hpos := Real.exp_pos (B t)
  have : y t = y t * Real.exp (-B t) * Real.exp (B t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hgt hpos.le

/-- Growth of the site ahead of a negative site: `-Z_{k+2}(t) ≤ -Z_{k+2}(a) exp ∫ₐᵗ (-Z_{k+1})`
(no sign assumption on `Z_{k+2}`). -/
theorem ahead_le {μ a b : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) (k : ℕ) :
    -(Z b (k + 2)) ≤ -(Z a (k + 2)) * Real.exp (∫ t in a..b, -(Z t (k + 1))) := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have hcm : ∀ t ∈ Icc a b, clampPath hab Z t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have h := le_mul_exp_integral_Icc (y := fun t => -(Z t (k + 2)))
    (y' := fun t => -(F μ (Z t) (k + 2))) (b := fun t => -(clampPath hab Z t (k + 1)))
    (a := a) (T := b) (continuous_coord_comp hc (k + 1)).neg
    (((coord (k + 2)).continuous.comp_continuousOn hZc).neg)
    (fun t ht => ((hasDerivWithinAt_coord (hZ t (Ico_subset_Icc_self ht)) (k + 2)).neg).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      simp only [F_apply, prev_succ, hcm t (Ico_subset_Icc_self ht)]
      nlinarith [mul_nonneg hμ (sq_nonneg (Z t (k + 3)))])
    b (right_mem_Icc.2 hab)
  have hI := integral_clampPath hab Z (fun z => -(z (k + 1)))
  simp only at hI h
  rwa [hI] at h


/-- **One-step amplitude bound.** During a tip phase of `Z_{k+1}` the site ahead, `Z_{k+2}`,
grows at most by the factor `exp((π/2 + ½ ∫ (Z_{k-1})⁺)/√μ)`, whatever the tip amplitude.
So a front much larger than this factor times its pre-ignited neighbour collapses in one step. -/
theorem ignition_growth {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {k : ℕ}
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t k) (hv : ∀ t ∈ Ico a b, Z t (k + 1) < 0)
    (hw : Z a (k + 2) ≤ 0) :
    -(Z b (k + 2)) ≤ -(Z a (k + 2)) *
      Real.exp ((π / 2 + (∫ t in a..b, max (prev (Z t) k) 0) / 2) / Real.sqrt μ) := by
  have h1 := ahead_le hμ.le hab hZ k
  have h2 := tip_exposure hμ hab hZ hP hv
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have h3 : ∫ t in a..b, -(Z t (k + 1)) ≤
      (π / 2 + (∫ t in a..b, max (prev (Z t) k) 0) / 2) / Real.sqrt μ := by
    rw [le_div_iff₀ hs, mul_comm]; exact h2
  calc -(Z b (k + 2)) ≤ -(Z a (k + 2)) * Real.exp (∫ t in a..b, -(Z t (k + 1))) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (by linarith)

lemma split_bound {s I1 I2 L W : ℝ} (hs : 0 < s)
    (e1 : s * I1 ≤ π / 2 + s ^ 2 / 2 * L) (e2 : s * I2 ≤ π / 2 + W / 2) :
    I1 + I2 ≤ π / s + s / 2 * L + W / (2 * s) := by
  have h : s * (π / s + s / 2 * L + W / (2 * s)) = π + s ^ 2 / 2 * L + W / 2 := by
    field_simp
  have : s * (I1 + I2) ≤ s * (π / s + s / 2 * L + W / (2 * s)) := by
    rw [h]; linarith
  exact le_of_mul_le_mul_left this hs

/-- **Two-phase front bound.** Follow the site `Z_{k+3}` while the front passes two sites:
first `Z_{k+1}` is the tip (wake `Z_k ≥ 0`, ignition `Z_{k+2} < 0`) on `[a,b]`, then `Z_{k+2}`
is the tip (wake `Z_{k+1} ≥ 0`) on `[b,c]`. Then `Z_{k+3}` (the next tip) grows by at most
`exp(π/√μ)` times two explicit correction factors: the forward leak `∫ Z_{k+3}²/|Z_{k+2}|`
in the first phase and the older wake `∫ Z_k⁺` in the second. -/
theorem front_growth {μ a b c : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hbc : b ≤ c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F μ (Z t)) (Icc a c) t) {k : ℕ}
    (hw1 : ∀ t ∈ Icc a b, 0 ≤ Z t k) (htip1 : ∀ t ∈ Ico a b, Z t (k + 1) < 0)
    (hign : ∀ t ∈ Icc a b, Z t (k + 2) < 0)
    (hw2 : ∀ t ∈ Icc b c, 0 ≤ Z t (k + 1)) (htip2 : ∀ t ∈ Ico b c, Z t (k + 2) < 0)
    (h3 : Z a (k + 3) ≤ 0) :
    -(Z c (k + 3)) ≤ -(Z a (k + 3)) * Real.exp (π / Real.sqrt μ
        + Real.sqrt μ / 2 * (∫ t in a..b, Z t (k + 3) ^ 2 / -(Z t (k + 2)))
        + (∫ t in b..c, max (Z t k) 0) / (2 * Real.sqrt μ)) := by
  have hac : a ≤ c := hab.trans hbc
  have hZ1 : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t := fun t ht =>
    (hZ t (Icc_subset_Icc_right hbc ht)).mono (Icc_subset_Icc_right hbc)
  have hZ2 : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t := fun t ht =>
    (hZ t (Icc_subset_Icc_left hab ht)).mono (Icc_subset_Icc_left hab)
  have e1 := pair_exposure hμ hab hZ1 (k := k) (fun t ht => hw1 t (Ico_subset_Icc_self ht))
    htip1 hign
  have e2 := tip_exposure hμ hbc hZ2 (k := k + 1) hw2 htip2
  have e2' : Real.sqrt μ * ∫ t in b..c, -(Z t (k + 2)) ≤
      π / 2 + (∫ t in b..c, max (Z t k) 0) / 2 := by
    simpa using e2
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have e1' : Real.sqrt μ * (∫ t in a..b, -(Z t (k + 2))) ≤
      π / 2 + Real.sqrt μ ^ 2 / 2 * ∫ t in a..b, Z t (k + 3) ^ 2 / -(Z t (k + 2)) := by
    rw [hs2]; exact e1
  have hZc : ContinuousOn Z (Icc a c) := fun t ht => (hZ t ht).continuousWithinAt
  have hcont : ContinuousOn (fun t => -(Z t (k + 2))) (Icc a c) :=
    ((coord (k + 2)).continuous.comp_continuousOn hZc).neg
  have hi1 : IntervalIntegrable (fun t => -(Z t (k + 2))) MeasureTheory.volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc_right hbc)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => -(Z t (k + 2))) MeasureTheory.volume b c :=
    (hcont.mono (by rw [uIcc_of_le hbc]; exact Icc_subset_Icc_left hab)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hexp : ∫ t in a..c, -(Z t (k + 2)) ≤ π / Real.sqrt μ
        + Real.sqrt μ / 2 * (∫ t in a..b, Z t (k + 3) ^ 2 / -(Z t (k + 2)))
        + (∫ t in b..c, max (Z t k) 0) / (2 * Real.sqrt μ) := by
    rw [← hsplit]
    exact split_bound hs e1' e2'
  have hgrow := ahead_le hμ.le hac hZ (k + 1)
  calc -(Z c (k + 3)) ≤ -(Z a (k + 3)) * Real.exp (∫ t in a..c, -(Z t (k + 2))) := hgrow
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by linarith)


/-- **Pair energy.** While `Z_k ≥ 0` and `Z_{k+2} ≤ 0`, the quantity `Z_{k+1}² + μ Z_{k+2}²` is
nonincreasing. At the flip time of the tip `Z_{k+1}` this gives
`μ Z_{k+2}(b)² ≤ Z_{k+1}(a)² + μ Z_{k+2}(a)²`: one step amplifies by at most `1/√μ`. -/
theorem pair_energy {μ a b : ℝ} (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {k : ℕ}
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t k) (hu : ∀ t ∈ Icc a b, Z t (k + 2) ≤ 0) :
    Z b (k + 1) ^ 2 + μ * Z b (k + 2) ^ 2 ≤ Z a (k + 1) ^ 2 + μ * Z a (k + 2) ^ 2 := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc1 := (coord (k + 1)).continuous.comp_continuousOn hZc
  have hc2 := (coord (k + 2)).continuous.comp_continuousOn hZc
  have h := le_mul_exp_integral_Icc (y := fun t => Z t (k + 1) ^ 2 + μ * Z t (k + 2) ^ 2)
    (y' := fun t => -2 * (Z t k * Z t (k + 1) ^ 2) + 2 * μ ^ 2 * (Z t (k + 2) * Z t (k + 3) ^ 2))
    (b := fun _ => 0) (a := a) (T := b) continuous_const
    ((hc1.pow 2).add (continuousOn_const.mul (hc2.pow 2)))
    (fun t ht => by
      have hd := hZ t (Ico_subset_Icc_self ht)
      have h1 := (hasDerivWithinAt_coord hd (k + 1)).pow 2
      have h2 := ((hasDerivWithinAt_coord hd (k + 2)).pow 2).const_mul μ
      have h3 := (h1.add h2).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
      convert h3 using 1
      simp only [F_apply, prev_succ]
      push_cast
      ring)
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have e1 : 0 ≤ Z t k * Z t (k + 1) ^ 2 := mul_nonneg (hP t htc) (sq_nonneg _)
      have e2 : Z t (k + 2) * Z t (k + 3) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hu t htc) (sq_nonneg _)
      have e3 : 0 ≤ 2 * μ ^ 2 := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos e3 e2])
    b (right_mem_Icc.2 hab)
  simpa using h

/-! ### Sharpness of the constant `π/2`

For `μ > 0` the two-site solution `Z₀ = √μ tanh(√μ t)`, `Z₁ = -sech(√μ t)`, `Z_j = 0`
(`j ≥ 2`) has no older wake, keeps `Z₀ ≥ 0 > Z₁`, and `√μ ∫₀ᵀ |Z₁| = arctan(sinh(√μ T)) ↑ π/2`. -/

/-- The first two unit vectors of `ℓ²`. -/
def e0 : L2 := lp.single 2 0 (1 : ℝ)
def e1 : L2 := lp.single 2 1 (1 : ℝ)

/-- Profiles of the explicit two-site solution. -/
def shP (μ t : ℝ) : ℝ := Real.sqrt μ * (Real.sinh (Real.sqrt μ * t) / Real.cosh (Real.sqrt μ * t))
def shQ (μ t : ℝ) : ℝ := -(1 / Real.cosh (Real.sqrt μ * t))

/-- The explicit two-site solution. -/
def sharpSol (μ t : ℝ) : L2 := shP μ t • e0 + shQ μ t • e1

lemma sharpSol_apply (μ t : ℝ) (j : ℕ) :
    sharpSol μ t j = (if j = 0 then shP μ t else 0) + (if j = 1 then shQ μ t else 0) := by
  simp [sharpSol, e0, e1, lp.single_apply, Pi.single_apply]

@[simp] lemma sharpSol_zero (μ t : ℝ) : sharpSol μ t 0 = shP μ t := by simp [sharpSol_apply]
@[simp] lemma sharpSol_one (μ t : ℝ) : sharpSol μ t 1 = shQ μ t := by simp [sharpSol_apply]

lemma F_sharpSol (μ t : ℝ) :
    F μ (sharpSol μ t) = (μ * shQ μ t ^ 2) • e0 + (-(shP μ t * shQ μ t)) • e1 := by
  ext j
  rcases j with _ | _ | j
  · simp [F_apply, sharpSol_apply, e0, e1, lp.single_apply]
  · simp [F_apply, sharpSol_apply, e0, e1, lp.single_apply]
  · simp [F_apply, sharpSol_apply, e0, e1, lp.single_apply]

lemma hasDerivAt_shP' (μ t : ℝ) :
    HasDerivAt (shP μ) (Real.sqrt μ ^ 2 * shQ μ t ^ 2) t := by
  have hg : HasDerivAt (fun t => Real.sqrt μ * t) (Real.sqrt μ) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt μ)
  have hpos := Real.cosh_pos (Real.sqrt μ * t)
  have hdiv := (hg.sinh.div hg.cosh hpos.ne').const_mul (Real.sqrt μ)
  have key := Real.cosh_sq_sub_sinh_sq (Real.sqrt μ * t)
  have e1 : Real.cosh (Real.sqrt μ * t) * Real.sqrt μ * Real.cosh (Real.sqrt μ * t)
      - Real.sinh (Real.sqrt μ * t) * (Real.sinh (Real.sqrt μ * t) * Real.sqrt μ)
      = Real.sqrt μ := by linear_combination Real.sqrt μ * key
  convert hdiv using 1
  rw [e1]
  simp only [shQ]
  field_simp

lemma hasDerivAt_shP {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (shP μ) (μ * shQ μ t ^ 2) t := by
  have h := hasDerivAt_shP' μ t
  rwa [Real.sq_sqrt hμ.le] at h

lemma hasDerivAt_shQ {μ : ℝ} (t : ℝ) :
    HasDerivAt (shQ μ) (-(shP μ t * shQ μ t)) t := by
  have hg : HasDerivAt (fun t => Real.sqrt μ * t) (Real.sqrt μ) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt μ)
  have hpos := Real.cosh_pos (Real.sqrt μ * t)
  have hdiv := ((hasDerivAt_const t (1 : ℝ)).div hg.cosh hpos.ne').neg
  convert hdiv using 1
  simp only [shP, shQ]
  field_simp
  ring

lemma sharpSol_deriv {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    HasDerivAt (sharpSol μ) (F μ (sharpSol μ t)) t := by
  have h := ((hasDerivAt_shP hμ t).smul_const e0).add ((hasDerivAt_shQ (μ := μ) t).smul_const e1)
  rw [F_sharpSol]
  exact h

lemma sharp_exposure {μ : ℝ} (hμ : 0 < μ) (T : ℝ) :
    Real.sqrt μ * ∫ t in (0 : ℝ)..T, -(sharpSol μ t 1) =
      Real.arctan (Real.sinh (Real.sqrt μ * T)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hcoord : ∀ t, -(sharpSol μ t 1) = 1 / Real.cosh (Real.sqrt μ * t) := by
    intro t; rw [sharpSol_one, shQ, neg_neg]
  simp only [hcoord]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt
      (fun t => Real.arctan (Real.sinh (Real.sqrt μ * t)) / Real.sqrt μ)
      (1 / Real.cosh (Real.sqrt μ * x)) x := by
    intro x _
    have hg : HasDerivAt (fun t => Real.sqrt μ * t) (Real.sqrt μ) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt μ)
    have h3 := hg.sinh.arctan.div_const (Real.sqrt μ)
    convert h3 using 1
    have hpos := Real.cosh_pos (Real.sqrt μ * x)
    rw [← Real.cosh_sq']
    field_simp
  have hint : IntervalIntegrable (fun x => 1 / Real.cosh (Real.sqrt μ * x))
      MeasureTheory.volume 0 T := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun x => (Real.cosh_pos _).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sinh_zero, Real.arctan_zero, zero_div, sub_zero]
  field_simp

/-- **The constant `π/2` in `tip_exposure_zero` is optimal.** -/
theorem tip_exposure_sharp {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : ℝ → L2) (T : ℝ), 0 ≤ T ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ Z t 0) ∧ (∀ t ∈ Icc 0 T, Z t 1 < 0) ∧
      π / 2 - ε < Real.sqrt μ * ∫ t in (0 : ℝ)..T, -(Z t 1) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hlim := (tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atTop).1
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.1
    (hlim.eventually (lt_mem_nhds (by linarith : π / 2 - ε < π / 2)))
  set y := max y0 0 with hy
  refine ⟨sharpSol μ, y / Real.sqrt μ, div_nonneg (le_max_right _ _) hs.le, ?_, ?_, ?_, ?_⟩
  · intro t _; exact (sharpSol_deriv hμ t).hasDerivWithinAt
  · intro t ht
    have h1 : 0 ≤ Real.sinh (Real.sqrt μ * t) :=
      Real.sinh_nonneg_iff.2 (mul_nonneg hs.le ht.1)
    have h2 := Real.cosh_pos (Real.sqrt μ * t)
    rw [sharpSol_zero, shP]
    positivity
  · intro t _
    have h2 := Real.cosh_pos (Real.sqrt μ * t)
    rw [sharpSol_one, shQ]
    have : 0 < 1 / Real.cosh (Real.sqrt μ * t) := by positivity
    linarith
  · rw [sharp_exposure hμ]
    have e : Real.sqrt μ * (y / Real.sqrt μ) = y := by field_simp
    rw [e]
    have h1 : y ≤ Real.sinh y := Real.self_le_sinh_iff.2 (le_max_right _ _)
    calc π / 2 - ε < Real.arctan y := hy0 y (le_max_left _ _)
      _ ≤ Real.arctan (Real.sinh y) := Real.arctan_le_arctan h1

end Obukhov
