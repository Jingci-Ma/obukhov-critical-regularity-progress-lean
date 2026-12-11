import Obukhov.Shield

/-!
# Shielded steps: the older wake follows the wake, and the new tip follows the fuel

Notation as in `Obukhov/Collapse.lean` and `Obukhov/Shield.lean`: during a tip phase on `[b,c]`
the site behind the older wake is `E = Z_{m-1}` (`prev`), the older wake `D = Z_m`, the wake
`P = Z_{m+1}` (zero at `b`), the tip `-v = Z_{m+2}` with `v(b) = V`, and the ignition site
`-w = Z_{m+3}`. A step is *shielded* when `E ≥ q > 0` during the whole step.

Stage 9 bounded the older wake of a shielded step by the constant `D(b) + μ² V²/q`
(`shield_cap`). In the numerics the older wake follows the wake instead: it stays close to
`μ P²/E`. Here that is made precise and used.

* `shield_linear`: if `E ≥ q`, `0 ≤ P ≤ B`, `D ≤ D_m` and `μ B + r D_m ≤ r q` with `r ≥ 0`, then
  `D(t) ≤ D(b) e^{-q(t-b)} + r P(t)`. The older wake is a fixed fraction `r` of the wake, plus
  a decaying remainder.
* `sharp_angle_closed`, `sharp_angle`: the tip angle loses only `D P/(P² + μ v²)`, so with the
  bound above the loss is at most `r` times the angle speed plus half the remainder.
* `shielded_exposure`: `(1 - r) √μ ∫_b^c v ≤ π/2 + D(b)/(2q)` over the *whole* step, with
  `r = μ √μ V/(q - D_m)` and `D_m = D(b) + μ² V²/q`. No cap, no stopping time.
* `shielded_ignition`: the new tip is at most `exp((π/2 + D(b)/(2q))/((1-r)√μ))` times the
  fuel `w(b)`, whatever the size of the old tip `V`.
* `shielded_then_any`: after a shielded step, the tip two sites ahead is at most that factor
  divided by `√μ` times the fuel, plus the fuel two ahead. The old tip does not appear.
* `shielded_ignition_quarter`, `shielded_then_any_quarter`: `μ = 1/4`, `E ≥ 3V/4` and
  `D(b) ≤ V/32` give the factor `exp(5π/4 + 5/96) ≈ 53.5`.
-/

open Set
open scoped Real

noncomputable section
namespace Obukhov

/-! ### The older wake of a shielded step follows the wake -/

/-- **Linear shielding bound.** If the site behind the older wake stays `≥ q`, the wake stays in
`[0, B]`, the older wake stays `≤ D_m`, and `μ B + r D_m ≤ r q` with `r ≥ 0`, then the older wake
satisfies `Z_m(t) ≤ Z_m(b) e^{-q(t-b)} + r Z_{m+1}(t)`. -/
theorem shield_linear {μ b c q r B Dm : ℝ} (hμ : 0 ≤ μ) (hbc : b ≤ c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc b c, q ≤ prev (Z t) m) (hDm : ∀ t ∈ Icc b c, Z t m ≤ Dm)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hPB : ∀ t ∈ Icc b c, Z t (m + 1) ≤ B)
    (hDb : 0 ≤ Z b m) (hr : 0 ≤ r) (hpar : μ * B + r * Dm ≤ r * q) :
    ∀ t ∈ Icc b c, Z t m ≤ Z b m * Real.exp (-(q * (t - b))) + r * Z t (m + 1) := by
  have hZc : ContinuousOn Z (Icc b c) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hbc Z) := continuous_clampPath hbc hZc
  have hcm : ∀ t ∈ Icc b c, clampPath hbc Z t = Z t := fun t ht => clampPath_of_mem hbc Z ht
  have hexp : ∀ t, HasDerivAt (fun t => Real.exp (-(q * (t - b))))
      (Real.exp (-(q * (t - b))) * -(q * 1)) t := fun t =>
    (((hasDerivAt_id' t).sub_const b).const_mul q).neg.exp
  have hexpc : Continuous (fun t => Real.exp (-(q * (t - b)))) := by fun_prop
  have h := le_mul_exp_integral_Icc
    (y := fun t => Z t m - r * Z t (m + 1) - Z b m * Real.exp (-(q * (t - b))))
    (y' := fun t => F μ (Z t) m - r * F μ (Z t) (m + 1) -
      Z b m * (Real.exp (-(q * (t - b))) * -(q * 1)))
    (b := fun t => -(prev (clampPath hbc Z t) m)) (a := b) (T := c)
    (continuous_prev_comp hc m).neg
    ((((coord m).continuous.comp_continuousOn hZc).sub
      (continuousOn_const.mul ((coord (m + 1)).continuous.comp_continuousOn hZc))).sub
      (continuousOn_const.mul hexpc.continuousOn))
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have h1 := hasDerivWithinAt_coord (hZ t htc) m
      have h2 := hasDerivWithinAt_coord (hZ t htc) (m + 1)
      exact (((h1.sub (h2.const_mul r)).sub ((hexp t).hasDerivWithinAt.const_mul (Z b m))
        ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)))
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      simp only [F_apply, prev_succ, hcm t htc]
      have hEt := hE t htc
      have hDt := hDm t htc
      have hPt := hP t htc
      have hPBt := hPB t htc
      have hex := Real.exp_pos (-(q * (t - b)))
      have h1 : 0 ≤ (prev (Z t) m - q) * (Z b m * Real.exp (-(q * (t - b)))) :=
        mul_nonneg (by linarith) (mul_nonneg hDb hex.le)
      have h2 : 0 ≤ r * (μ * Z t (m + 2) ^ 2) := mul_nonneg hr (mul_nonneg hμ (sq_nonneg _))
      have h3 : μ * Z t (m + 1) + r * Z t m - r * prev (Z t) m ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hPBt hμ
        have := mul_le_mul_of_nonneg_left hDt hr
        have := mul_le_mul_of_nonneg_left hEt hr
        linarith
      have h4 : Z t (m + 1) * (μ * Z t (m + 1) + r * Z t m - r * prev (Z t) m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hPt h3
      nlinarith [h1, h2, h4])
  intro t ht
  have h' := h t ht
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h'
  have hy0 : Z b m - r * Z b (m + 1) - Z b m ≤ 0 := by
    have := mul_nonneg hr (hP b (left_mem_Icc.2 hbc)); linarith
  have hpos := Real.exp_pos (∫ s in b..t, -(prev (clampPath hbc Z s) m))
  have : (Z b m - r * Z b (m + 1) - Z b m) *
      Real.exp (∫ s in b..t, -(prev (clampPath hbc Z s) m)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hy0 hpos.le
  linarith

/-! ### The tip angle with a linear older-wake bound -/

/-- Algebraic heart of the sharp angle estimate: if `d ≤ e + r p` with `e, r ≥ 0`, the tip angle
`arctan(p/(s V))` grows at least at rate `(1 - r) s V - e/2`. -/
lemma sharp_angle_alg {s μ p V d w r e : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = μ) (hp : 0 ≤ p)
    (hV : 0 < V) (hr : 0 ≤ r) (he : 0 ≤ e) (hd : d ≤ e + r * p) :
    s * V - r * (s * V) - e / 2 - 1 / (1 + (p / (s * V)) ^ 2) *
      (((μ * V ^ 2 - d * p) * (s * V) - p * (s * (-(μ * w ^ 2) - p * V))) / (s * V) ^ 2) ≤ 0 := by
  subst hs2
  have hsV : 0 < s * V := mul_pos hs hV
  have hQ : 0 < s ^ 2 * V ^ 2 + p ^ 2 := by positivity
  have e1 : 1 / (1 + (p / (s * V)) ^ 2) *
      (((s ^ 2 * V ^ 2 - d * p) * (s * V) - p * (s * (-(s ^ 2 * w ^ 2) - p * V))) / (s * V) ^ 2)
      = (s * V * (s ^ 2 * V ^ 2 + p ^ 2) - s * d * p * V + s ^ 3 * p * w ^ 2)
          / (s ^ 2 * V ^ 2 + p ^ 2) := by
    field_simp
    ring
  rw [e1, sub_nonpos, le_div_iff₀ hQ]
  have hspV : 0 ≤ s * p * V := by positivity
  have h1 : s * p * V * d ≤ s * p * V * (e + r * p) := mul_le_mul_of_nonneg_left hd hspV
  have h2 : 0 ≤ e * (s * V - p) ^ 2 := mul_nonneg he (sq_nonneg _)
  have h3 : 0 ≤ r * (s * V) * (s * V) ^ 2 := by positivity
  have h4 : 0 ≤ s ^ 3 * p * w ^ 2 := by positivity
  nlinarith [h1, h2, h3, h4]

/-- **Sharp tip angle, closed interval.** Scalar form: `P ≥ 0` the wake, `v > 0` the tip,
`D` the older wake with `D ≤ e + r P` (`e ≥ 0`, `r ≥ 0`), `w` the ignition site,
`X' = v`, `Y' = e`. Then `(1 - r) √μ (X(b) - X(a)) ≤ π/2 - θ(a) + (Y(b) - Y(a))/2`. -/
theorem sharp_angle_closed {μ a b r : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hr : 0 ≤ r)
    {P v D w X Y e : ℝ → ℝ}
    (hPc : ContinuousOn P (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hXc : ContinuousOn X (Icc a b)) (hYc : ContinuousOn Y (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt P (μ * v t ^ 2 - D t * P t) (Ici t) t)
    (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (-(μ * w t ^ 2) - P t * v t) (Ici t) t)
    (hX' : ∀ t ∈ Ico a b, HasDerivWithinAt X (v t) (Ici t) t)
    (hY' : ∀ t ∈ Ico a b, HasDerivWithinAt Y (e t) (Ici t) t)
    (he : ∀ t ∈ Ico a b, 0 ≤ e t) (hDle : ∀ t ∈ Ico a b, D t ≤ e t + r * P t)
    (hP0 : ∀ t ∈ Icc a b, 0 ≤ P t) (hv0 : ∀ t ∈ Icc a b, 0 < v t) :
    (1 - r) * Real.sqrt μ * (X b - X a) ≤
      π / 2 - Real.arctan (P a / (Real.sqrt μ * v a)) + (Y b - Y a) / 2 := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  set s := Real.sqrt μ with hs_def
  set h : ℝ → ℝ := fun t => s * X t - r * (s * X t) - Y t / 2 - Real.arctan (P t / (s * v t))
    with hh_def
  have hθc : ContinuousOn (fun t => Real.arctan (P t / (s * v t))) (Icc a b) := by
    have : ContinuousOn (fun t => P t / (s * v t)) (Icc a b) :=
      hPc.div (continuousOn_const.mul hvc) (fun t ht => (mul_pos hs (hv0 t ht)).ne')
    exact Real.continuous_arctan.comp_continuousOn this
  have hhc : ContinuousOn h (Icc a b) :=
    (((continuousOn_const.mul hXc).sub (continuousOn_const.mul (continuousOn_const.mul hXc))).sub
      (hYc.div_const 2)).sub hθc
  have hh' : ∀ t ∈ Ico a b, HasDerivWithinAt h
      (s * v t - r * (s * v t) - e t / 2 - 1 / (1 + (P t / (s * v t)) ^ 2) *
        (((μ * v t ^ 2 - D t * P t) * (s * v t) - P t * (s * (-(μ * w t ^ 2) - P t * v t)))
          / (s * v t) ^ 2)) (Ici t) t := by
    intro t ht
    have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hq := (hv' t ht).const_mul s
    have hρ := (hP' t ht).div hq (mul_pos hs (hv0 t htc)).ne'
    have hθ' := (Real.hasDerivAt_arctan (P t / (s * v t))).comp_hasDerivWithinAt t hρ
    exact ((((hX' t ht).const_mul s).sub (((hX' t ht).const_mul s).const_mul r)).sub
      ((hY' t ht).div_const 2)).sub hθ'
  have key := image_le_of_deriv_right_le_deriv_boundary hhc hh'
    (B := fun _ => h a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have htc : t ∈ Icc a b := Ico_subset_Icc_self ht
      exact sharp_angle_alg hs hs2 (hP0 t htc) (hv0 t htc) hr (he t ht) (hDle t ht))
  have hb := key (right_mem_Icc.2 hab)
  have hlt := Real.arctan_lt_pi_div_two (P b / (s * v b))
  simp only [hh_def] at hb
  have e1 : (1 - r) * s * (X b - X a) =
      (s * X b - r * (s * X b)) - (s * X a - r * (s * X a)) := by ring
  rw [e1]
  linarith

/-- **Sharp tip angle.** As `sharp_angle_closed`, but the tip need only be positive on `[a,b)`:
the right endpoint may be the flip time. -/
theorem sharp_angle {μ a b r : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hr : 0 ≤ r)
    {P v D w X Y e : ℝ → ℝ}
    (hPc : ContinuousOn P (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (hXc : ContinuousOn X (Icc a b)) (hYc : ContinuousOn Y (Icc a b))
    (hP' : ∀ t ∈ Ico a b, HasDerivWithinAt P (μ * v t ^ 2 - D t * P t) (Ici t) t)
    (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (-(μ * w t ^ 2) - P t * v t) (Ici t) t)
    (hX' : ∀ t ∈ Ico a b, HasDerivWithinAt X (v t) (Ici t) t)
    (hY' : ∀ t ∈ Ico a b, HasDerivWithinAt Y (e t) (Ici t) t)
    (he : ∀ t ∈ Ico a b, 0 ≤ e t) (hDle : ∀ t ∈ Ico a b, D t ≤ e t + r * P t)
    (hP0 : ∀ t ∈ Icc a b, 0 ≤ P t) (hv0 : ∀ t ∈ Ico a b, 0 < v t) :
    (1 - r) * Real.sqrt μ * (X b - X a) ≤
      π / 2 - Real.arctan (P a / (Real.sqrt μ * v a)) + (Y b - Y a) / 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have := Real.arctan_lt_pi_div_two (P a / (Real.sqrt μ * v a))
    simp only [sub_self, mul_zero, zero_div, add_zero]
    linarith
  have hcl : ∀ t ∈ Ico a b, (1 - r) * Real.sqrt μ * (X t - X a) - (Y t - Y a) / 2 ≤
      π / 2 - Real.arctan (P a / (Real.sqrt μ * v a)) := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    have hsub' : Ico a t ⊆ Ico a b := Ico_subset_Ico_right ht.2.le
    have hsub'' : Icc a t ⊆ Ico a b := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    have := sharp_angle_closed hμ ht.1 hr (hPc.mono hsub) (hvc.mono hsub) (hXc.mono hsub)
      (hYc.mono hsub) (fun x hx => hP' x (hsub' hx)) (fun x hx => hv' x (hsub' hx))
      (fun x hx => hX' x (hsub' hx)) (fun x hx => hY' x (hsub' hx))
      (fun x hx => he x (hsub' hx)) (fun x hx => hDle x (hsub' hx))
      (fun x hx => hP0 x (hsub hx)) (fun x hx => hv0 x (hsub'' hx))
    linarith
  have hgc : ContinuousOn
      (fun t => (1 - r) * Real.sqrt μ * (X t - X a) - (Y t - Y a) / 2) (Icc a b) :=
    (continuousOn_const.mul (hXc.sub continuousOn_const)).sub
      ((hYc.sub continuousOn_const).div_const 2)
  have hmem : b ∈ closure (Ico a b) := by
    rw [closure_Ico hlt.ne]; exact right_mem_Icc.2 hab
  have := ContinuousWithinAt.closure_le
    (f := fun t => (1 - r) * Real.sqrt μ * (X t - X a) - (Y t - Y a) / 2)
    (g := fun _ => π / 2 - Real.arctan (P a / (Real.sqrt μ * v a))) hmem
    ((hgc b (right_mem_Icc.2 hab)).mono Ico_subset_Icc_self) continuousWithinAt_const hcl
  simp only at this
  linarith

/-! ### Shielded steps -/

/-- **Exposure of a shielded step.** A tip phase on `[b,c]` starts at a flip (`Z_{m+1}(b) = 0`,
`Z_{m+2}(b) = -V`); the site behind the older wake stays `≥ q > 0`, the older wake and the wake
stay `≥ 0`, and the tip stays negative until `c`. If `r ≥ 0` satisfies
`μ √μ V + r (D(b) + μ² V²/q) ≤ r q`, then `(1 - r) √μ ∫_b^c v ≤ π/2 + D(b)/(2q)`. -/
theorem shielded_exposure {μ b c q r V : ℝ} (hμ : 0 < μ) (hbc : b ≤ c) (hq : 0 < q)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc b c, q ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico b c, Z t (m + 2) < 0)
    (hvc : Z c (m + 2) ≤ 0) (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) (hr : 0 ≤ r)
    (hpar : μ * (Real.sqrt μ * V) + r * (Z b m + μ ^ 2 * V ^ 2 / q) ≤ r * q) :
    (1 - r) * Real.sqrt μ * ∫ t in b..c, -(Z t (m + 2)) ≤ π / 2 + Z b m / (2 * q) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hbmem : b ∈ Icc b c := left_mem_Icc.2 hbc
  have hv' : ∀ t ∈ Icc b c, Z t (m + 2) ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact hvc
    · exact (hv t ⟨ht.1, h⟩).le
  have hV0 : 0 ≤ V := by have := hv' b hbmem; rw [hV] at this; linarith
  -- the older wake is bounded (Stage 9), and the wake is at most `√μ V`
  have hcap := shield_cap hμ.le hq hbc hZ hE hD hv' hP0 hV
  have hPB : ∀ t ∈ Icc b c, Z t (m + 1) ≤ Real.sqrt μ * V := by
    intro t ht
    have hpe := pair_energy ht.1 (sol_restrict hZ le_rfl ht.2) (k := m)
      (fun x hx => hD x ⟨hx.1, hx.2.trans ht.2⟩) (fun x hx => hv' x ⟨hx.1, hx.2.trans ht.2⟩)
    rw [hP0, hV] at hpe
    have h3 := mul_nonneg hμ.le (sq_nonneg (Z t (m + 2)))
    have h4 : Z t (m + 1) ^ 2 ≤ (Real.sqrt μ * V) ^ 2 := by
      rw [mul_pow, hs2]; nlinarith
    have h5 : 0 ≤ Real.sqrt μ * V := mul_nonneg hs.le hV0
    nlinarith [hP t ht]
  have hlin := shield_linear hμ.le hbc hZ hE hcap hP hPB (hD b hbmem) hr hpar
  -- the sharp angle along the solution
  have hZc : ContinuousOn Z (Icc b c) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hbc Z) := continuous_clampPath hbc hZc
  have hcm : ∀ t ∈ Icc b c, clampPath hbc Z t = Z t := fun t ht => clampPath_of_mem hbc Z ht
  have g1 : Continuous (fun t => -(clampPath hbc Z t (m + 2))) :=
    (continuous_coord_comp hc (m + 2)).neg
  have hderiv : ∀ t ∈ Ico b c, HasDerivWithinAt Z (F μ (Z t)) (Ici t) t := fun t ht =>
    (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hexp : ∀ t, HasDerivAt (fun t => Z b m / q * (1 - Real.exp (-(q * (t - b)))))
      (Z b m * Real.exp (-(q * (t - b)))) t := by
    intro t
    have h1 := ((((hasDerivAt_id' t).sub_const b).const_mul q).neg.exp.const_sub 1).const_mul
      (Z b m / q)
    convert h1 using 1
    simp only [Pi.neg_apply]
    field_simp
  have main := sharp_angle hμ hbc hr (P := fun t => Z t (m + 1)) (v := fun t => -(Z t (m + 2)))
    (D := fun t => Z t m) (w := fun t => Z t (m + 3))
    (X := fun u => ∫ t in b..u, -(clampPath hbc Z t (m + 2)))
    (Y := fun t => Z b m / q * (1 - Real.exp (-(q * (t - b)))))
    (e := fun t => Z b m * Real.exp (-(q * (t - b))))
    ((coord (m + 1)).continuous.comp_continuousOn hZc)
    (((coord (m + 2)).continuous.comp_continuousOn hZc).neg)
    (continuous_primitive' g1 b).continuousOn
    (by fun_prop)
    (fun t ht => by
      have h1 := hasDerivWithinAt_coord (hderiv t ht) (m + 1)
      convert h1 using 1
      simp only [F_apply, prev_succ]; ring)
    (fun t ht => by
      have h1 := (hasDerivWithinAt_coord (hderiv t ht) (m + 2)).neg
      convert h1 using 1
      simp only [F_apply, prev_succ]; ring)
    (fun t ht => (hasDerivWithinAt_primitive g1 b t _).congr_deriv
      (by simp only [hcm t (Ico_subset_Icc_self ht)]))
    (fun t _ => (hexp t).hasDerivWithinAt)
    (fun t _ => mul_nonneg (hD b hbmem) (Real.exp_pos _).le)
    (fun t ht => hlin t (Ico_subset_Icc_self ht))
    hP (fun t ht => neg_pos.2 (hv t ht))
  have hX := integral_clampPath hbc Z (fun z => -(z (m + 2)))
  simp only [intervalIntegral.integral_same, sub_zero, hP0, zero_div, Real.arctan_zero,
    sub_self, mul_zero, neg_zero, Real.exp_zero] at main
  simp only at hX
  rw [hX] at main
  have hY : Z b m / q * (1 - Real.exp (-(q * (c - b)))) ≤ Z b m / q := by
    have h1 := Real.exp_pos (-(q * (c - b)))
    have h2 : 0 ≤ Z b m / q := div_nonneg (hD b hbmem) hq.le
    nlinarith
  have e2 : Z b m / (2 * q) = Z b m / q / 2 := by field_simp
  rw [e2]
  linarith

/-- **Ignition of a shielded step.** Under the hypotheses of `shielded_exposure`, with `r < 1`
and fuel `-Z_{m+3}(b) ≥ 0`, the new tip is at most
`exp((π/2 + D(b)/(2q))/((1 - r)√μ))` times the fuel, whatever the size of the old tip. -/
theorem shielded_ignition {μ b c q r V : ℝ} (hμ : 0 < μ) (hbc : b ≤ c) (hq : 0 < q)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc b c, q ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico b c, Z t (m + 2) < 0)
    (hvc : Z c (m + 2) ≤ 0) (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V)
    (hw0 : Z b (m + 3) ≤ 0) (hr : 0 ≤ r) (hr1 : r < 1)
    (hpar : μ * (Real.sqrt μ * V) + r * (Z b m + μ ^ 2 * V ^ 2 / q) ≤ r * q) :
    -(Z c (m + 3)) ≤
      -(Z b (m + 3)) * Real.exp ((π / 2 + Z b m / (2 * q)) / ((1 - r) * Real.sqrt μ)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hX := shielded_exposure hμ hbc hq hZ hE hD hP hv hvc hP0 hV hr hpar
  have hpos : 0 < (1 - r) * Real.sqrt μ := mul_pos (by linarith) hs
  have hX' : ∫ t in b..c, -(Z t (m + 2)) ≤ (π / 2 + Z b m / (2 * q)) / ((1 - r) * Real.sqrt μ) := by
    rw [le_div_iff₀ hpos]; linarith
  have hah := ahead_le hμ.le hbc hZ (m + 1)
  have hw : 0 ≤ -(Z b (m + 3)) := by linarith
  calc -(Z c (m + 3)) ≤ -(Z b (m + 3)) * Real.exp (∫ t in b..c, -(Z t (m + 2))) := hah
    _ ≤ -(Z b (m + 3)) * Real.exp ((π / 2 + Z b m / (2 * q)) / ((1 - r) * Real.sqrt μ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hX') hw

/-- **The front after a shielded step.** A shielded step for the tip `Z_{m+2}` on `[a,b]`
(starting at a flip, ending when `Z_{m+2}` reaches `0`), followed by any interval `[b,c]` on which
`Z_{m+2} ≥ 0` and `Z_{m+4} ≤ 0`. Then `-Z_{m+4}(c) ≤ (G/√μ) u₁ + w₀'` with
`G = exp((π/2 + D(a)/(2q))/((1 - r)√μ))`, `u₁ = -Z_{m+3}(a)` the fuel of the first step and
`w₀' = -Z_{m+4}(b)`. The old tip `-Z_{m+2}(a)` enters only through the shielding condition. -/
theorem shielded_then_any {μ a b c q r : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hbc : b ≤ c)
    (hq : 0 < q) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F μ (Z t)) (Icc a c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc a b, q ≤ prev (Z t) m) (hD : ∀ t ∈ Icc a b, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico a b, Z t (m + 2) < 0)
    (hvb : Z b (m + 2) ≤ 0) (hP0 : Z a (m + 1) = 0) (hw0 : Z a (m + 3) ≤ 0)
    (hwb : Z b (m + 3) ≤ 0) (hr : 0 ≤ r) (hr1 : r < 1)
    (hpar : μ * (Real.sqrt μ * -(Z a (m + 2))) +
      r * (Z a m + μ ^ 2 * (-(Z a (m + 2))) ^ 2 / q) ≤ r * q)
    (h2P : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (h2w : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0) :
    -(Z c (m + 4)) ≤
      Real.exp ((π / 2 + Z a m / (2 * q)) / ((1 - r) * Real.sqrt μ)) / Real.sqrt μ *
        -(Z a (m + 3)) + -(Z b (m + 4)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hZ1 := sol_restrict hZ le_rfl hbc
  have hZ2 := sol_restrict hZ hab le_rfl
  have hign := shielded_ignition hμ hab hq hZ1 hE hD hP hv hvb hP0 (V := -(Z a (m + 2)))
    (neg_neg _).symm hw0 hr hr1 hpar
  have hpe : Z c (m + 3) ^ 2 + μ * Z c (m + 4) ^ 2 ≤ Z b (m + 3) ^ 2 + μ * Z b (m + 4) ^ 2 :=
    pair_energy hbc hZ2 (k := m + 2) h2P h2w
  have hx0 : 0 ≤ -(Z c (m + 4)) := by linarith [h2w c (right_mem_Icc.2 hbc)]
  have hA : 0 ≤ -(Z b (m + 3)) := by linarith
  have hB : 0 ≤ -(Z b (m + 4)) := by linarith [h2w b (left_mem_Icc.2 hbc)]
  have h' : μ * (-(Z c (m + 4))) ^ 2 ≤ (-(Z b (m + 3))) ^ 2 + μ * (-(Z b (m + 4))) ^ 2 := by
    have e1 : (-(Z c (m + 4))) ^ 2 = Z c (m + 4) ^ 2 := by ring
    have e2 : (-(Z b (m + 3))) ^ 2 = Z b (m + 3) ^ 2 := by ring
    have e3 : (-(Z b (m + 4))) ^ 2 = Z b (m + 4) ^ 2 := by ring
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (Z c (m + 3))]
  have hx := le_of_mu_sq hμ hx0 hA hB h'
  have h1 : -(Z b (m + 3)) / Real.sqrt μ ≤
      -(Z a (m + 3)) * Real.exp ((π / 2 + Z a m / (2 * q)) / ((1 - r) * Real.sqrt μ)) /
        Real.sqrt μ := div_le_div_of_nonneg_right hign hs.le
  have e : -(Z a (m + 3)) * Real.exp ((π / 2 + Z a m / (2 * q)) / ((1 - r) * Real.sqrt μ)) /
      Real.sqrt μ = Real.exp ((π / 2 + Z a m / (2 * q)) / ((1 - r) * Real.sqrt μ)) /
        Real.sqrt μ * -(Z a (m + 3)) := by ring
  linarith

/-! ### `μ = 1/4` -/

/-- The parameter inequality at `μ = 1/4`, `r = 1/5`, when `q ≥ 3V/4` and `0 ≤ D(b) ≤ V/32`. -/
lemma quarter_shield_par {V q Db : ℝ} (hV : 0 ≤ V) (hq : 3 / 4 * V ≤ q) (hq0 : 0 < q)
    (hDb : Db ≤ V / 32) :
    1 / 4 * (Real.sqrt (1 / 4) * V) + 1 / 5 * (Db + (1 / 4) ^ 2 * V ^ 2 / q) ≤ 1 / 5 * q := by
  rw [sqrt_quarter]
  have h1 : (1 / 4 : ℝ) ^ 2 * V ^ 2 / q ≤ V / 12 := by
    rw [div_le_iff₀ hq0]; nlinarith
  nlinarith

/-- The exponent at `μ = 1/4`, `r = 1/5`, when `q ≥ 3V/4`, `V > 0` and `0 ≤ D(b) ≤ V/32`. -/
lemma quarter_shield_exp {V q Db : ℝ} (hV : 0 < V) (hq : 3 / 4 * V ≤ q) (hDb : Db ≤ V / 32) :
    (π / 2 + Db / (2 * q)) / ((1 - 1 / 5) * Real.sqrt (1 / 4)) ≤ 5 * π / 4 + 5 / 96 := by
  rw [sqrt_quarter]
  have hq0 : 0 < q := by linarith
  have h1 : Db / (2 * q) ≤ 1 / 48 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have e : (π / 2 + Db / (2 * q)) / ((1 - 1 / 5) * (1 / 2)) = 5 / 2 * (π / 2 + Db / (2 * q)) := by
    ring
  rw [e]
  linarith

/-- **Ignition of a shielded step at `μ = 1/4`.** If the site behind the older wake stays
`≥ 3V/4` and the older wake starts in `[0, V/32]`, the new tip is at most
`exp(5π/4 + 5/96) ≈ 53.5` times the fuel. -/
theorem shielded_ignition_quarter {b c V : ℝ} (hbc : b < c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F (1 / 4) (Z t)) (Icc b c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc b c, 3 / 4 * V ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico b c, Z t (m + 2) < 0)
    (hvc : Z c (m + 2) ≤ 0) (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V)
    (hw0 : Z b (m + 3) ≤ 0) (hDb : Z b m ≤ V / 32) :
    -(Z c (m + 3)) ≤ -(Z b (m + 3)) * Real.exp (5 * π / 4 + 5 / 96) := by
  have hVpos : 0 < V := by
    have := hv b (left_mem_Ico.2 hbc); rw [hV] at this; linarith
  have hq0 : 0 < 3 / 4 * V := by linarith
  have h := shielded_ignition (μ := 1 / 4) (r := 1 / 5) (q := 3 / 4 * V) (by norm_num) hbc.le hq0
    hZ hE hD hP hv hvc hP0 hV hw0 (by norm_num) (by norm_num)
    (quarter_shield_par hVpos.le le_rfl hq0 hDb)
  have hw : 0 ≤ -(Z b (m + 3)) := by linarith
  calc -(Z c (m + 3)) ≤ _ := h
    _ ≤ -(Z b (m + 3)) * Real.exp (5 * π / 4 + 5 / 96) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (quarter_shield_exp hVpos le_rfl hDb)) hw

/-- **The front after a shielded step at `μ = 1/4`.** Under the hypotheses of
`shielded_then_any` with `E ≥ 3V/4` on the first step (`V = -Z_{m+2}(a)`) and `0 ≤ D(a) ≤ V/32`:
`-Z_{m+4}(c) ≤ 2 exp(5π/4 + 5/96) u₁ + w₀' ≈ 107 u₁ + w₀'`. -/
theorem shielded_then_any_quarter {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F (1 / 4) (Z t)) (Icc a c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc a b, 3 / 4 * -(Z a (m + 2)) ≤ prev (Z t) m)
    (hD : ∀ t ∈ Icc a b, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico a b, Z t (m + 2) < 0)
    (hvb : Z b (m + 2) ≤ 0) (hP0 : Z a (m + 1) = 0) (hw0 : Z a (m + 3) ≤ 0)
    (hwb : Z b (m + 3) ≤ 0) (hDb : Z a m ≤ -(Z a (m + 2)) / 32)
    (h2P : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (h2w : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0) :
    -(Z c (m + 4)) ≤ 2 * Real.exp (5 * π / 4 + 5 / 96) * -(Z a (m + 3)) + -(Z b (m + 4)) := by
  set V := -(Z a (m + 2)) with hVdef
  have hVpos : 0 < V := by have := hv a (left_mem_Ico.2 hab); linarith
  have hq0 : 0 < 3 / 4 * V := by linarith
  have h := shielded_then_any (μ := 1 / 4) (r := 1 / 5) (q := 3 / 4 * V) (by norm_num) hab.le hbc
    hq0 hZ hE hD hP hv hvb hP0 hw0 hwb (by norm_num) (by norm_num)
    (quarter_shield_par hVpos.le le_rfl hq0 hDb) h2P h2w
  have hu : 0 ≤ -(Z a (m + 3)) := by linarith
  have hexp := Real.exp_le_exp.2 (quarter_shield_exp hVpos le_rfl hDb)
  rw [sqrt_quarter] at h hexp
  have e : Real.exp (5 * π / 4 + 5 / 96) / (1 / 2) = 2 * Real.exp (5 * π / 4 + 5 / 96) := by ring
  have h2 : Real.exp ((π / 2 + Z a m / (2 * (3 / 4 * V))) / ((1 - 1 / 5) * (1 / 2))) / (1 / 2) *
      -(Z a (m + 3)) ≤ Real.exp (5 * π / 4 + 5 / 96) / (1 / 2) * -(Z a (m + 3)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp (by norm_num)) hu
  rw [e] at h2
  linarith

end Obukhov
