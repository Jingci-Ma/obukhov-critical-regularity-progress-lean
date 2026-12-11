import Obukhov.Collapse

/-!
# A capped older wake: a sharper clean step, and shielding

Notation as in `Obukhov/Collapse.lean`: during a tip phase on `[b,c]` the older wake is
`D = Z_m`, the wake `P = Z_{m+1}` (zero at `b`), the tip `-v = Z_{m+2}` with `v(b) = V`, and the
ignition site `-w = Z_{m+3}`. The site behind the older wake is `E = Z_{m-1}` (`prev`).

Stage 8 controlled the refill of the older wake by the decay of the tip. That costs `μ √μ V L`,
which is close to the true refill when nothing drains the older wake, and it forces a large
exposure constant. In the numerics the older wake of a clean step stays much smaller, because
the site behind it, the older wake of the preceding blocked step, drains it (*shielding*). Here
the older wake is assumed to stay below a fixed multiple `δ √μ V` of the initial pair radius
while the tip is at least `κ V`: a *capped* step.

* `pair_energy_capped`: with `0 ≤ D ≤ D_m` and `0 ≤ P ≤ B`, the pair energy loses at most
  `2 D_m B ∫P` plus the energy handed to the ignition site.
* `capped_region_DP`, `capped_exposure`, `capped_step`, `capped_step_bound`: the clean step of
  Stage 8 with the cap in place of the refill bound. The parameter inequality becomes
  `δ² ≤ ρ² (1 - 2 δ L - 2 √μ η² Ξ)`.
* `capped_two_step`, `capped_then_any`: two steps contract by `κ/μ` (up to fuel terms) when the
  second or the first of them is capped.
* `shield_cap`: if the site behind the older wake stays `≥ q`, the older wake stays below
  `D(b) + μ² V²/q` (`wake_le`), so the cap holds when that is at most `δ √μ V`
  (`shielded_two_step`).
* `capped_two_step_quarter`, `capped_then_any_quarter`: `μ = 1/4`, cap `δ = 3/20`, contraction
  factor `4/5`, fuel constant `11 e^{16/3}` (Stage 8: `201 e^{20}`).
-/

open Set
open scoped Real

noncomputable section
namespace Obukhov

/-- **Pair energy under a capped older wake.** If `0 ≤ Z_m ≤ D_m` and `0 ≤ Z_{m+1} ≤ B` on
`[a,b]`, then `P² + μ v²` loses at most `2 D_m B ∫ P` plus the energy `2 μ² ∫ v w²` handed to
the ignition site. -/
theorem pair_energy_capped {μ a b B Dm : ℝ} (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) {m : ℕ}
    (hD : ∀ t ∈ Icc a b, 0 ≤ Z t m) (hDm : ∀ t ∈ Icc a b, Z t m ≤ Dm)
    (hP : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (hPB : ∀ t ∈ Icc a b, Z t (m + 1) ≤ B) :
    ∀ t ∈ Icc a b, Z a (m + 1) ^ 2 + μ * Z a (m + 2) ^ 2 ≤
      Z t (m + 1) ^ 2 + μ * Z t (m + 2) ^ 2 + 2 * Dm * B * (∫ s in a..t, Z s (m + 1))
        + 2 * μ ^ 2 * ∫ s in a..t, -(Z s (m + 2)) * Z s (m + 3) ^ 2 := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have hcm : ∀ t ∈ Icc a b, clampPath hab Z t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have g1 : Continuous (fun t => clampPath hab Z t (m + 1)) := continuous_coord_comp hc (m + 1)
  have g2 : Continuous (fun t => -(clampPath hab Z t (m + 2)) * clampPath hab Z t (m + 3) ^ 2) :=
    (continuous_coord_comp hc (m + 2)).neg.mul ((continuous_coord_comp hc (m + 3)).pow 2)
  have hc1 := (coord (m + 1)).continuous.comp_continuousOn hZc
  have hc2 := (coord (m + 2)).continuous.comp_continuousOn hZc
  set I : ℝ → ℝ := fun r => ∫ s in a..r, clampPath hab Z s (m + 1) with hIdef
  set J : ℝ → ℝ := fun r => ∫ s in a..r,
    -(clampPath hab Z s (m + 2)) * clampPath hab Z s (m + 3) ^ 2 with hJdef
  have hI' : ∀ t, HasDerivAt I (clampPath hab Z t (m + 1)) t := fun t =>
    (g1.integral_hasStrictDerivAt a t).hasDerivAt
  have hJ' : ∀ t, HasDerivAt J (-(clampPath hab Z t (m + 2)) * clampPath hab Z t (m + 3) ^ 2) t :=
    fun t => (g2.integral_hasStrictDerivAt a t).hasDerivAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun t => (hI' t).continuousAt
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun t => (hJ' t).continuousAt
  have h := le_mul_exp_integral_Icc
    (y := fun t => -(Z t (m + 1) ^ 2 + μ * Z t (m + 2) ^ 2
        + 2 * Dm * B * I t + 2 * μ ^ 2 * J t))
    (y' := fun t => 2 * (Z t m * Z t (m + 1) ^ 2) - 2 * Dm * B * Z t (m + 1))
    (b := fun _ => 0) (a := a) (T := b) continuous_const
    ((((hc1.pow 2).add (continuousOn_const.mul (hc2.pow 2))).add
      (continuousOn_const.mul hIc.continuousOn)).add
      (continuousOn_const.mul hJc.continuousOn)).neg
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have hd := hZ t htc
      have h1 := (hasDerivWithinAt_coord hd (m + 1)).pow 2
      have h2 := ((hasDerivWithinAt_coord hd (m + 2)).pow 2).const_mul μ
      have h3 := (hI' t).const_mul (2 * Dm * B)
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
      have hP0 := hP t htc
      have hB0 : 0 ≤ B := (hP t htc).trans (hPB t htc)
      have e2 : Z t (m + 1) ^ 2 ≤ B * Z t (m + 1) := by nlinarith [hPB t htc]
      have e3 : Z t m * Z t (m + 1) ^ 2 ≤ Z t m * (B * Z t (m + 1)) :=
        mul_le_mul_of_nonneg_left e2 (hD t htc)
      have e4 : Z t m * (B * Z t (m + 1)) ≤ Dm * (B * Z t (m + 1)) :=
        mul_le_mul_of_nonneg_right (hDm t htc) (mul_nonneg hB0 hP0)
      simp only [zero_mul]
      nlinarith [e3, e4])
  intro t ht
  have h' := h t ht
  have hIt : I t = ∫ s in a..t, Z s (m + 1) :=
    integral_clampPath_of_mem hab Z (fun z => z (m + 1)) ht
  have hJt : J t = ∫ s in a..t, -(Z s (m + 2)) * Z s (m + 3) ^ 2 :=
    integral_clampPath_of_mem hab Z (fun z => -(z (m + 2)) * z (m + 3) ^ 2) ht
  have hIa : I a = 0 := by simp [hIdef]
  have hJa : J a = 0 := by simp [hJdef]
  simp only [intervalIntegral.integral_zero, Real.exp_zero, mul_one, hIa, hJa] at h'
  rw [← hIt, ← hJt]
  nlinarith [h']

/-- Algebra of the capped step: from the cap, the pair-energy bound and the parameter
inequality, `D P ≤ ρ (P² + μ v²)`. -/
lemma capped_pointwise {μ s V L η ρ Ξ δ D P v I J : ℝ} (hs : 0 < s) (hμs : μ = s * s)
    (hV : 0 < V) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hIL : I ≤ L) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hDle : D ≤ δ * s * V)
    (hpe : μ * V ^ 2 ≤ P ^ 2 + μ * v ^ 2 + 2 * (δ * s * V) * (s * V) * I + 2 * μ ^ 2 * J)
    (hJ : J ≤ η ^ 2 * V ^ 2 * (Ξ / s))
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * s * η ^ 2 * Ξ)) :
    D * P ≤ ρ * (P ^ 2 + μ * v ^ 2) := by
  have hμ0 : 0 ≤ μ := by rw [hμs]; positivity
  have e1 : 2 * (δ * s * V) * (s * V) * I ≤ μ * V ^ 2 * (2 * δ * L) := by
    have f1 : 2 * (δ * s * V) * (s * V) * I ≤ 2 * (δ * s * V) * (s * V) * L :=
      mul_le_mul_of_nonneg_left hIL (by positivity)
    have e : 2 * (δ * s * V) * (s * V) * L = μ * V ^ 2 * (2 * δ * L) := by rw [hμs]; ring
    linarith
  have e2 : 2 * μ ^ 2 * J ≤ μ * V ^ 2 * (2 * s * η ^ 2 * Ξ) := by
    have f1 : 2 * μ ^ 2 * J ≤ 2 * μ ^ 2 * (η ^ 2 * V ^ 2 * (Ξ / s)) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    have e : 2 * μ ^ 2 * (η ^ 2 * V ^ 2 * (Ξ / s)) = μ * V ^ 2 * (2 * s * η ^ 2 * Ξ) := by
      rw [hμs]; field_simp
    linarith
  have hR2n : 0 ≤ P ^ 2 + μ * v ^ 2 := by positivity
  have hRmin : μ * V ^ 2 * (1 - 2 * δ * L - 2 * s * η ^ 2 * Ξ) ≤ P ^ 2 + μ * v ^ 2 := by
    have e : μ * V ^ 2 * (1 - 2 * δ * L - 2 * s * η ^ 2 * Ξ) =
        μ * V ^ 2 - μ * V ^ 2 * (2 * δ * L) - μ * V ^ 2 * (2 * s * η ^ 2 * Ξ) := by ring
    rw [e]
    linarith
  have hD2 : D ^ 2 ≤ ρ ^ 2 * (P ^ 2 + μ * v ^ 2) := by
    have f1 : D ^ 2 ≤ (δ * s * V) ^ 2 := pow_le_pow_left₀ hD hDle 2
    have f2 : (δ * s * V) ^ 2 = μ * V ^ 2 * δ ^ 2 := by rw [hμs]; ring
    have f3 : μ * V ^ 2 * δ ^ 2 ≤ μ * V ^ 2 * (ρ ^ 2 * (1 - 2 * δ * L - 2 * s * η ^ 2 * Ξ)) :=
      mul_le_mul_of_nonneg_left hpar (by positivity)
    have f4 : ρ ^ 2 * (μ * V ^ 2 * (1 - 2 * δ * L - 2 * s * η ^ 2 * Ξ)) ≤
        ρ ^ 2 * (P ^ 2 + μ * v ^ 2) := mul_le_mul_of_nonneg_left hRmin (sq_nonneg _)
    have e : μ * V ^ 2 * (ρ ^ 2 * (1 - 2 * δ * L - 2 * s * η ^ 2 * Ξ)) =
        ρ ^ 2 * (μ * V ^ 2 * (1 - 2 * δ * L - 2 * s * η ^ 2 * Ξ)) := by ring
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

/-- **Capped region.** On an initial interval `[b,t']` of a step that starts at a flip, where the
tip is still at least `κ V`, the ignited fuel at most `η V`, the exposure at most `Ξ/√μ`, and the
older wake at most `δ √μ V`, the older wake satisfies `D P ≤ ρ (P² + μ v²)`. -/
theorem capped_region_DP {μ b t' κ L η ρ Ξ δ V : ℝ} (hμ : 0 < μ) (hbt : b ≤ t')
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b t', HasDerivWithinAt Z (F μ (Z t)) (Icc b t') t) {m : ℕ}
    (hD : ∀ t ∈ Icc b t', 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b t', 0 ≤ Z t (m + 1)) (hw : ∀ t ∈ Icc b t', Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V)
    (hVpos : 0 < V) (hκL : Real.exp (-L) ≤ κ) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hcap : ∀ t ∈ Icc b t', Z t m ≤ δ * Real.sqrt μ * V)
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * Real.sqrt μ * η ^ 2 * Ξ))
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
  have hpel := pair_energy_capped hbt hZ hD hcap hP hPB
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
  rw [hP0, hV] at hpe
  have hpe' : μ * V ^ 2 ≤ Z t (m + 1) ^ 2 + μ * (-(Z t (m + 2))) ^ 2 +
      2 * (δ * Real.sqrt μ * V) * (Real.sqrt μ * V) * (∫ r in b..t, Z r (m + 1)) +
      2 * μ ^ 2 * (∫ r in b..t, -(Z r (m + 2)) * Z r (m + 3) ^ 2) := by
    have e1 : (0 : ℝ) ^ 2 + μ * (-V) ^ 2 = μ * V ^ 2 := by ring
    have e2 : (-(Z t (m + 2))) ^ 2 = Z t (m + 2) ^ 2 := by ring
    rw [e1] at hpe
    rw [e2]
    linarith
  exact capped_pointwise hs hμs hVpos hρ hδ hIL (hD t ht) (hP t ht) (hcap t ht) hpe' hJle hpar

/-- **Capped exposure.** Under the hypotheses of `capped_region_DP` on `[b,t']`,
`(1-ρ) √μ ∫_b^{t'} |tip| < π/2`. -/
theorem capped_exposure {μ b t' κ L η ρ Ξ δ V : ℝ} (hμ : 0 < μ) (hbt : b ≤ t')
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b t', HasDerivWithinAt Z (F μ (Z t)) (Icc b t') t) {m : ℕ}
    (hD : ∀ t ∈ Icc b t', 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b t', 0 ≤ Z t (m + 1)) (hw : ∀ t ∈ Icc b t', Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V)
    (hVpos : 0 < V) (hκL : Real.exp (-L) ≤ κ) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hcap : ∀ t ∈ Icc b t', Z t m ≤ δ * Real.sqrt μ * V)
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * Real.sqrt μ * η ^ 2 * Ξ))
    (hreg : ∀ t ∈ Icc b t', κ * V ≤ -(Z t (m + 2)))
    (hwsmall : ∀ t ∈ Icc b t', -(Z t (m + 3)) ≤ η * V)
    (hXle : ∀ t ∈ Icc b t', (∫ r in b..t, -(Z r (m + 2))) ≤ Ξ / Real.sqrt μ) :
    (1 - ρ) * Real.sqrt μ * ∫ t in b..t', -(Z t (m + 2)) < π / 2 := by
  have hDP := capped_region_DP hμ hbt hZ hD hP hw hP0 hV hVpos hκL hρ hδ hcap hpar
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

/-- **Capped step.** A tip phase on `[b,c]` that starts at a flip (`Z_{m+1}(b) = 0`), with tip
`V = -Z_{m+2}(b) > 0` and ignited fuel `w₀ = -Z_{m+3}(b)`, whose older wake stays at most
`δ √μ V` while the tip is at least `κ V`. Let `e^{-L} ≤ κ ≤ 1`, `0 ≤ ρ < 1`,
`π/2 ≤ (1-ρ) Ξ` and `δ² ≤ ρ² (1 - 2δL - 2√μ η² Ξ)`. If `w₀ e^{Ξ/√μ} ≤ η V`, then
`μ Z_{m+3}(c)² ≤ κ² V² + μ (w₀ e^{Ξ/√μ})²`. -/
theorem capped_step {μ b c κ L η ρ Ξ δ V w₀ : ℝ} (hμ : 0 < μ) (hbc : b < c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico b c, Z t (m + 2) < 0)
    (hvc : Z c (m + 2) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) (hw0 : Z b (m + 3) = -w₀)
    (hcap : ∀ t ∈ Icc b c, κ * V ≤ -(Z t (m + 2)) → Z t m ≤ δ * Real.sqrt μ * V)
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hδ : 0 ≤ δ)
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * Real.sqrt μ * η ^ 2 * Ξ))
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
    have hexp := capped_exposure hμ ht'.1 (sol_restrict hZ le_rfl hT'c.2)
      (fun t ht => hD t (hsub ht)) (fun t ht => hP t (hsub ht))
      (fun t ht => hw t (hsub ht)) hP0 hV hVpos hκL hρ hδ
      (fun t ht => hcap t (hsub ht) (hreg t ⟨ht.1, ht.2.trans ht'.2⟩)) hpar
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
    have hcap' : μ * Z c (m + 3) ^ 2 ≤ Z T (m + 2) ^ 2 +
        μ * (Z b (m + 3) * Real.exp (∫ r in b..T, -(Z r (m + 2)))) ^ 2 :=
      step_cap hμ0 hZ (k := m + 1) hP hw hT
    rw [hw0, ← hXeq T hT] at hcap'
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
    rw [hZT] at hcap'
    linarith

/-- **Capped step, final form.** Under the hypotheses of `capped_step`, without the size
condition on the fuel and with `η > 0`: `-Z_{m+3}(c) ≤ κ V/√μ + (1 + 1/(η √μ)) e^{Ξ/√μ} w₀`. -/
theorem capped_step_bound {μ b c κ L η ρ Ξ δ V w₀ : ℝ} (hμ : 0 < μ) (hbc : b < c)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1)) (hv : ∀ t ∈ Ico b c, Z t (m + 2) < 0)
    (hvc : Z c (m + 2) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 3) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) (hw0 : Z b (m + 3) = -w₀)
    (hcap : ∀ t ∈ Icc b c, κ * V ≤ -(Z t (m + 2)) → Z t m ≤ δ * Real.sqrt μ * V)
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hδ : 0 ≤ δ)
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * Real.sqrt μ * η ^ 2 * Ξ)) :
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
  · have h := capped_step hμ hbc hZ hD hP hv hvc hw hP0 hV hw0 hcap hκ1 hκL hρ hρ1 hΞ hδ
      hpar hbig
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
    have hw1 : w₀ ≤ Real.exp (Ξ / Real.sqrt μ) * w₀ := le_mul_of_one_le_left hw0n he1
    have hκV : 0 ≤ κ * V / Real.sqrt μ := by positivity
    have e3 : (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * w₀ =
        Real.exp (Ξ / Real.sqrt μ) * w₀ + 1 / (η * Real.sqrt μ) * Real.exp (Ξ / Real.sqrt μ) * w₀ := by
      ring
    rw [e3]
    linarith

/-- **Two steps, the second capped.** A phase on `[a,b]` with wake `Z_{m+1} ≥ 0` and
`Z_{m+3} ≤ 0` that ends with the flip of `Z_{m+2}` at `b`, followed by a capped step on `[b,c]`
for the tip `Z_{m+3}` (older wake `Z_{m+1} ≤ δ √μ V` while the tip is `≥ κ V`):
`-Z_{m+4}(c) ≤ (κ/μ) v₁ + (κ/√μ) u₁ + C w₀`. -/
theorem capped_two_step {μ a b c κ L η ρ Ξ δ : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hbc : b < c)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F μ (Z t)) (Icc a c) t) {m : ℕ}
    (h1P : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (h1w : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0)
    (h1v : Z a (m + 2) ≤ 0) (hflip : Z b (m + 2) = 0)
    (hD : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1))
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (hv : ∀ t ∈ Ico b c, Z t (m + 3) < 0)
    (hvc : Z c (m + 3) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hcap : ∀ t ∈ Icc b c, κ * -(Z b (m + 3)) ≤ -(Z t (m + 3)) →
      Z t (m + 1) ≤ δ * Real.sqrt μ * -(Z b (m + 3)))
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hδ : 0 ≤ δ)
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * Real.sqrt μ * η ^ 2 * Ξ)) :
    -(Z c (m + 4)) ≤ κ / μ * -(Z a (m + 2)) + κ / Real.sqrt μ * -(Z a (m + 3)) +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * -(Z b (m + 4)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hκ : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκL
  have hZ1 := sol_restrict hZ le_rfl hbc.le
  have hZ2 := sol_restrict hZ hab le_rfl
  have hstep := capped_step_bound hμ hbc hZ2 (m := m + 1) (V := -(Z b (m + 3)))
    (w₀ := -(Z b (m + 4))) hD hP hv hvc hw hflip (neg_neg _).symm (neg_neg _).symm hcap
    hκ1 hκL hη hρ hρ1 hΞ hδ hpar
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

/-- `x / √μ / √μ = x / μ`. -/
lemma div_sqrt_div_sqrt {μ x : ℝ} (hμ : 0 < μ) : x / Real.sqrt μ / Real.sqrt μ = x / μ := by
  rw [div_div, Real.mul_self_sqrt hμ.le]

/-- **Two steps, the first capped.** A capped step on `[a,b]` for the tip `Z_{m+2}` that starts
at a flip (`Z_{m+1}(a) = 0`), followed by any interval `[b,c]` on which the old tip `Z_{m+2}` is
`≥ 0` and `Z_{m+4} ≤ 0` (the next tip phase, or part of it): by the energy cap of the second
interval, `-Z_{m+4}(c) ≤ (κ/μ) v₁ + (C/√μ) u₁ + w₀'`, with `v₁ = -Z_{m+2}(a)`,
`u₁ = -Z_{m+3}(a)` and `w₀' = -Z_{m+4}(b)`. -/
theorem capped_then_any {μ a b c κ L η ρ Ξ δ : ℝ} (hμ : 0 < μ) (hab : a < b) (hbc : b ≤ c)
    {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F μ (Z t)) (Icc a c) t) {m : ℕ}
    (hD : ∀ t ∈ Icc a b, 0 ≤ Z t m) (hP : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1))
    (hv : ∀ t ∈ Ico a b, Z t (m + 2) < 0) (hvb : Z b (m + 2) ≤ 0)
    (hw : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0) (hP0 : Z a (m + 1) = 0)
    (hcap : ∀ t ∈ Icc a b, κ * -(Z a (m + 2)) ≤ -(Z t (m + 2)) →
      Z t m ≤ δ * Real.sqrt μ * -(Z a (m + 2)))
    (h2P : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (h2w : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hδ : 0 ≤ δ)
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * Real.sqrt μ * η ^ 2 * Ξ)) :
    -(Z c (m + 4)) ≤ κ / μ * -(Z a (m + 2)) +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) / Real.sqrt μ * -(Z a (m + 3)) +
      -(Z b (m + 4)) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hZ1 := sol_restrict hZ le_rfl hbc
  have hZ2 := sol_restrict hZ hab.le le_rfl
  have hstep := capped_step_bound hμ hab hZ1 (V := -(Z a (m + 2))) (w₀ := -(Z a (m + 3)))
    hD hP hv hvb hw hP0 (neg_neg _).symm (neg_neg _).symm hcap hκ1 hκL hη hρ hρ1 hΞ hδ hpar
  have hpe : Z c (m + 3) ^ 2 + μ * Z c (m + 4) ^ 2 ≤ Z b (m + 3) ^ 2 + μ * Z b (m + 4) ^ 2 :=
    pair_energy hbc hZ2 (k := m + 2) h2P h2w
  have hbmem : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hx0 : 0 ≤ -(Z c (m + 4)) := by linarith [h2w c (right_mem_Icc.2 hbc)]
  have hA : 0 ≤ -(Z b (m + 3)) := by linarith [hw b hbmem]
  have hB : 0 ≤ -(Z b (m + 4)) := by linarith [h2w b (left_mem_Icc.2 hbc)]
  have h' : μ * (-(Z c (m + 4))) ^ 2 ≤ (-(Z b (m + 3))) ^ 2 + μ * (-(Z b (m + 4))) ^ 2 := by
    have e1 : (-(Z c (m + 4))) ^ 2 = Z c (m + 4) ^ 2 := by ring
    have e2 : (-(Z b (m + 3))) ^ 2 = Z b (m + 3) ^ 2 := by ring
    have e3 : (-(Z b (m + 4))) ^ 2 = Z b (m + 4) ^ 2 := by ring
    rw [e1, e2, e3]
    nlinarith [sq_nonneg (Z c (m + 3))]
  have hx := le_of_mu_sq hμ hx0 hA hB h'
  have h1 : -(Z b (m + 3)) / Real.sqrt μ ≤ (κ * -(Z a (m + 2)) / Real.sqrt μ +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * -(Z a (m + 3))) /
        Real.sqrt μ := div_le_div_of_nonneg_right hstep hs.le
  have e : (κ * -(Z a (m + 2)) / Real.sqrt μ +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * -(Z a (m + 3))) /
        Real.sqrt μ = κ / μ * -(Z a (m + 2)) +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) / Real.sqrt μ *
        -(Z a (m + 3)) := by
    rw [add_div, div_sqrt_div_sqrt hμ]
    ring
  linarith

/-- **Shielding.** If the site behind the older wake stays at least `q > 0` during a tip phase
that starts at a flip, the older wake stays below `D(b) + μ² V²/q`, however long the phase lasts
(`wake_le` with the pair-energy bound `P ≤ √μ V`). -/
theorem shield_cap {μ b c q V : ℝ} (hμ : 0 ≤ μ) (hq : 0 < q) (hbc : b ≤ c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc b c, HasDerivWithinAt Z (F μ (Z t)) (Icc b c) t) {m : ℕ}
    (hE : ∀ t ∈ Icc b c, q ≤ prev (Z t) m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t m)
    (hv : ∀ t ∈ Icc b c, Z t (m + 2) ≤ 0)
    (hP0 : Z b (m + 1) = 0) (hV : Z b (m + 2) = -V) :
    ∀ t ∈ Icc b c, Z t m ≤ Z b m + μ ^ 2 * V ^ 2 / q := by
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ
  have hPV : ∀ t ∈ Icc b c, Z t (m + 1) ^ 2 ≤ (Real.sqrt μ * V) ^ 2 := by
    intro t ht
    have hpe := pair_energy ht.1 (sol_restrict hZ le_rfl ht.2) (k := m)
      (fun r hr => hD r ⟨hr.1, hr.2.trans ht.2⟩) (fun r hr => hv r ⟨hr.1, hr.2.trans ht.2⟩)
    rw [hP0, hV] at hpe
    have e : (Real.sqrt μ * V) ^ 2 = μ * V ^ 2 := by rw [mul_pow, hs2]
    have e2 : (0 : ℝ) ^ 2 + μ * (-V) ^ 2 = μ * V ^ 2 := by ring
    have h3 := mul_nonneg hμ (sq_nonneg (Z t (m + 2)))
    rw [e]
    linarith
  have hwk := wake_le hμ hq hZ hE hD hPV
  intro t ht
  have h1 := hwk t ht
  have he : Real.exp (-(q * (t - b))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hq.le (sub_nonneg.2 ht.1)
    linarith
  have h2 : Z b m * Real.exp (-(q * (t - b))) ≤ Z b m :=
    mul_le_of_le_one_right (hD b (left_mem_Icc.2 hbc)) he
  have e : μ * (Real.sqrt μ * V) ^ 2 / q = μ ^ 2 * V ^ 2 / q := by
    rw [mul_pow, hs2]; ring
  rw [e] at h1
  linarith

/-- **Two steps with shielding.** As `capped_two_step`, but the cap of the second step comes from
shielding: the site `Z_m` behind its older wake stays `≥ q > 0` on `[b,c]`, and
`Z_{m+1}(b) + μ² V²/q ≤ δ √μ V` with `V = -Z_{m+3}(b)`. -/
theorem shielded_two_step {μ a b c q κ L η ρ Ξ δ : ℝ} (hμ : 0 < μ) (hab : a ≤ b) (hbc : b < c)
    (hq : 0 < q) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F μ (Z t)) (Icc a c) t) {m : ℕ}
    (h1P : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (h1w : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0)
    (h1v : Z a (m + 2) ≤ 0) (hflip : Z b (m + 2) = 0)
    (hE : ∀ t ∈ Icc b c, q ≤ Z t m) (hD : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1))
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (hv : ∀ t ∈ Ico b c, Z t (m + 3) < 0)
    (hvc : Z c (m + 3) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hsh : Z b (m + 1) + μ ^ 2 * (-(Z b (m + 3))) ^ 2 / q ≤ δ * Real.sqrt μ * -(Z b (m + 3)))
    (hκ1 : κ ≤ 1) (hκL : Real.exp (-L) ≤ κ) (hη : 0 < η)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hΞ : π / 2 ≤ (1 - ρ) * Ξ) (hδ : 0 ≤ δ)
    (hpar : δ ^ 2 ≤ ρ ^ 2 * (1 - 2 * δ * L - 2 * Real.sqrt μ * η ^ 2 * Ξ)) :
    -(Z c (m + 4)) ≤ κ / μ * -(Z a (m + 2)) + κ / Real.sqrt μ * -(Z a (m + 3)) +
      (1 + 1 / (η * Real.sqrt μ)) * Real.exp (Ξ / Real.sqrt μ) * -(Z b (m + 4)) := by
  have hZ2 := sol_restrict hZ hab le_rfl
  have hvle : ∀ t ∈ Icc b c, Z t (m + 3) ≤ 0 := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact hvc
    · exact (hv t ⟨ht.1, h⟩).le
  have hsc := shield_cap hμ.le hq hbc.le hZ2 (m := m + 1) (V := -(Z b (m + 3)))
    (fun t ht => by rw [prev_succ]; exact hE t ht) hD hvle hflip (neg_neg _).symm
  exact capped_two_step hμ hab hbc hZ h1P h1w h1v hflip hD hP hv hvc hw
    (fun t ht _ => (hsc t ht).trans hsh) hκ1 hκL hη hρ hρ1 hΞ hδ hpar

/-! ### The instance `μ = 1/4`

Parameters: cap `δ = 3/20`, `κ = 1/5`, `L = 33/20`, `ρ = 1/4`, `Ξ = 8/3`, `η = 1/5`. Then
`κ/μ = 4/5`, `κ/√μ = 2/5` and `(1 + 1/(η √μ)) e^{Ξ/√μ} = 11 e^{16/3}`. -/

lemma capped_quarter_constants :
    (1 / 5 : ℝ) / (1 / 4) = 4 / 5 ∧ (1 / 5 : ℝ) / (1 / 2) = 2 / 5 ∧
      (1 + 1 / ((1 / 5 : ℝ) * (1 / 2))) * Real.exp ((8 / 3) / (1 / 2)) = 11 * Real.exp (16 / 3) ∧
      (1 + 1 / ((1 / 5 : ℝ) * (1 / 2))) * Real.exp ((8 / 3) / (1 / 2)) / (1 / 2) =
        22 * Real.exp (16 / 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num; ring⟩

/-- **Two steps, the second capped, `μ = 1/4`.** If the older wake of the second step stays at
most `(3/40) V` while its tip is at least `V/5`, then
`-Z_{m+4}(c) ≤ (4/5) v₁ + (2/5) u₁ + 11 e^{16/3} w₀`. -/
theorem capped_two_step_quarter {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F (1 / 4) (Z t)) (Icc a c) t) {m : ℕ}
    (h1P : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1)) (h1w : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0)
    (h1v : Z a (m + 2) ≤ 0) (hflip : Z b (m + 2) = 0)
    (hD : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 1))
    (hP : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (hv : ∀ t ∈ Ico b c, Z t (m + 3) < 0)
    (hvc : Z c (m + 3) ≤ 0) (hw : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0)
    (hcap : ∀ t ∈ Icc b c, 1 / 5 * -(Z b (m + 3)) ≤ -(Z t (m + 3)) →
      Z t (m + 1) ≤ 3 / 40 * -(Z b (m + 3))) :
    -(Z c (m + 4)) ≤ 4 / 5 * -(Z a (m + 2)) + 2 / 5 * -(Z a (m + 3)) +
      11 * Real.exp (16 / 3) * -(Z b (m + 4)) := by
  have hs := sqrt_quarter
  have h := capped_two_step (μ := 1 / 4) (κ := 1 / 5) (L := 33 / 20) (η := 1 / 5) (ρ := 1 / 4)
    (Ξ := 8 / 3) (δ := 3 / 20) (by norm_num) hab hbc hZ h1P h1w h1v hflip hD hP hv hvc hw
    (fun t ht h => by rw [hs]; have := hcap t ht h; linarith)
    (by norm_num) exp_neg_33_20_le (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.pi_le_four]) (by norm_num) (by rw [hs]; norm_num)
  obtain ⟨e1, e2, e3, -⟩ := capped_quarter_constants
  rw [hs, e1, e2, e3] at h
  exact h

/-- **Two steps, the first capped, `μ = 1/4`.** If the older wake of the first step stays at
most `(3/40) v₁` while its tip is at least `v₁/5`, then after any following interval on which
the old tip is `≥ 0` and `Z_{m+4} ≤ 0`,
`-Z_{m+4}(c) ≤ (4/5) v₁ + 22 e^{16/3} u₁ + w₀'`. -/
theorem capped_then_any_quarter {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a c, HasDerivWithinAt Z (F (1 / 4) (Z t)) (Icc a c) t) {m : ℕ}
    (hD : ∀ t ∈ Icc a b, 0 ≤ Z t m) (hP : ∀ t ∈ Icc a b, 0 ≤ Z t (m + 1))
    (hv : ∀ t ∈ Ico a b, Z t (m + 2) < 0) (hvb : Z b (m + 2) ≤ 0)
    (hw : ∀ t ∈ Icc a b, Z t (m + 3) ≤ 0) (hP0 : Z a (m + 1) = 0)
    (hcap : ∀ t ∈ Icc a b, 1 / 5 * -(Z a (m + 2)) ≤ -(Z t (m + 2)) →
      Z t m ≤ 3 / 40 * -(Z a (m + 2)))
    (h2P : ∀ t ∈ Icc b c, 0 ≤ Z t (m + 2)) (h2w : ∀ t ∈ Icc b c, Z t (m + 4) ≤ 0) :
    -(Z c (m + 4)) ≤ 4 / 5 * -(Z a (m + 2)) + 22 * Real.exp (16 / 3) * -(Z a (m + 3)) +
      -(Z b (m + 4)) := by
  have hs := sqrt_quarter
  have h := capped_then_any (μ := 1 / 4) (κ := 1 / 5) (L := 33 / 20) (η := 1 / 5) (ρ := 1 / 4)
    (Ξ := 8 / 3) (δ := 3 / 20) (by norm_num) hab hbc hZ hD hP hv hvb hw hP0
    (fun t ht h => by rw [hs]; have := hcap t ht h; linarith) h2P h2w
    (by norm_num) exp_neg_33_20_le (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.pi_le_four]) (by norm_num) (by rw [hs]; norm_num)
  obtain ⟨e1, -, -, e4⟩ := capped_quarter_constants
  rw [hs, e1, e4] at h
  exact h

end Obukhov
