import Obukhov.Rescale

/-!
# Global solutions and the Kiselev–Zlatoš notion of solution

* `global_solution`, `global_unique`: the solutions on `[0,T]` given by `global_existence`
  patch to one solution on `[0,∞)`, and solutions on `[0,∞)` are unique.
* `KZSol`: the notion of solution used by Kiselev–Zlatoš (IMRN 2005, Prop. 2.1) and
  Cheskidov–Dai–Palasek: a curve in `C([0,T]; H^α)` whose coordinates satisfy the Obukhov
  equations. `H^α` is represented through its isometry with `ℓ²`, `X_k ↦ ρ^(k+1) X_k`
  (`Hnorm2_eq`).
* `kz_iff`: a `KZSol` is exactly an `ℓ²`-valued `C¹` solution of `Z' = F_μ Z` after the
  change of variables. The nontrivial direction (coordinatewise derivatives plus continuity
  in `ℓ²` give a derivative in `ℓ²`) goes through the integral equation.
* `obukhov_KZ_global`: for `H^α` data with bounded negative runs there is a global
  solution in the Kiselev–Zlatoš sense, and it is unique in that class.
-/

open Set Metric
open scoped NNReal

noncomputable section

namespace Obukhov

/-! ### Continuity of the vector field -/

lemma continuous_F {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : Continuous (F μ) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hb : ∀ x ∈ closedBall z 1, ‖x‖ ≤ ‖z‖ + 1 := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_add_le z (x - z)
    simp only [add_sub_cancel] at this
    linarith
  have hl : LipschitzOnWith ⟨5 * (‖z‖ + 1), by positivity⟩ (F μ) (closedBall z 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact F_lip hμ0 hμ1 (by positivity) x y (hb x hx) (hb y hy)
  exact hl.continuousOn.continuousAt (closedBall_mem_nhds z one_pos)

/-! ### Patching to `[0,∞)` -/

/-- **Global solution on `[0,∞)`** for `ℓ²` data with bounded negative runs. -/
theorem global_solution {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (Z0 : L2) {L : ℕ}
    (hrun : NegRunBound Z0 L) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t := by
  choose S hS0 hS _ using fun n : ℕ =>
    global_existence hμ0 hμ1 Z0 hrun (T := (n : ℝ)) (Nat.cast_nonneg n)
  have agree : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m), S n t = S m t := by
    intro n m
    apply unique hμ0 hμ1 (T := min (n : ℝ) m)
    · intro t ht
      exact (hS n t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).mono
        (Icc_subset_Icc_right (min_le_left _ _))
    · intro t ht
      exact (hS m t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).mono
        (Icc_subset_Icc_right (min_le_right _ _))
    · rw [hS0, hS0]
  let N : ℝ → ℕ := fun t => ⌈t⌉₊ + 1
  have hN : ∀ t, t < (N t : ℝ) := fun t => by
    have := Nat.le_ceil t
    simp only [N]; push_cast; linarith
  refine ⟨fun t => S (N t) t, hS0 _, fun t ht => ?_⟩
  set n := N t with hn
  have heq : ∀ s ∈ Icc (0 : ℝ) n, S (N s) s = S n s := fun s hs =>
    agree (N s) n s ⟨hs.1, le_min (hN s).le hs.2⟩
  have h1 : HasDerivWithinAt (S n) (F μ (S n t)) (Icc 0 n) t := hS n t ⟨ht, (hN t).le⟩
  have h2 : HasDerivWithinAt (fun s => S (N s) s) (F μ (S n t)) (Icc 0 n) t :=
    h1.congr (fun s hs => heq s hs) (heq t ⟨ht, (hN t).le⟩)
  have hmem : Icc (0 : ℝ) n ∈ nhdsWithin t (Ici 0) :=
    mem_nhdsWithin.2 ⟨Iio (n : ℝ), isOpen_Iio, hN t, fun s hs => ⟨hs.2, le_of_lt hs.1⟩⟩
  exact h2.mono_of_mem_nhdsWithin hmem

/-- **Uniqueness on `[0,∞)`.** -/
theorem global_unique {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z W : ℝ → L2}
    (hZ : ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t)
    (hW : ∀ t, 0 ≤ t → HasDerivWithinAt W (F μ (W t)) (Ici 0) t)
    (h0 : Z 0 = W 0) : ∀ t, 0 ≤ t → Z t = W t := fun t ht =>
  unique hμ0 hμ1 (T := t) (fun s hs => (hZ s hs.1).mono Icc_subset_Ici_self)
    (fun s hs => (hW s hs.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

/-! ### Coordinatewise solutions are `ℓ²` solutions -/

/-- If `Z` is continuous into `ℓ²` and every coordinate solves its equation, then `Z` is
differentiable in `ℓ²` and solves `Z' = F_μ Z`. -/
theorem hasDerivWithinAt_of_coord {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    {Z : ℝ → L2} (hZc : ContinuousOn Z (Icc 0 T))
    (hZk : ∀ k, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Z s k) (F μ (Z t) k) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t := by
  have hZp : Continuous (fun u => Z (pclamp hT u)) :=
    hZc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun u => (projIcc 0 T hT u).2)
  set g : ℝ → L2 := fun u => F μ (Z (pclamp hT u)) with hgdef
  have hg : Continuous g := (continuous_F hμ0 hμ1).comp hZp
  set W : ℝ → L2 := fun u => Z 0 + ∫ s in (0 : ℝ)..u, g s with hWdef
  have hW : ∀ u, HasDerivAt W (g u) u := fun u =>
    ((hg.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add (Z 0)
  have hgk : ∀ k, Continuous (fun u => g u k) := fun k => (coord k).continuous.comp hg
  have hWZ : ∀ t ∈ Icc 0 T, Z t = W t := by
    intro t ht
    ext k
    have hcomm := (coord k).intervalIntegral_comp_comm (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    simp only [coord_apply] at hcomm
    have hftc : ∫ s in (0 : ℝ)..t, g s k = Z t k - Z 0 k := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      · exact ((coord k).continuous.comp_continuousOn hZc).mono (Icc_subset_Icc_right ht.2)
      · intro s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have h := (hZk k s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
        simpa [hgdef, pclamp_of_mem hT hsT] using h
      · exact (hgk k).intervalIntegrable (μ := MeasureTheory.volume) 0 t
    simp only [hWdef, lp.coeFn_add, Pi.add_apply, ← hcomm, hftc]
    ring
  intro t ht
  have h := ((hW t).hasDerivWithinAt (s := Icc 0 T)).congr (fun s hs => hWZ s hs) (hWZ t ht)
  simpa [hgdef, pclamp_of_mem hT ht] using h

/-! ### The Kiselev–Zlatoš notion of solution -/

/-- `X` is a solution on `[0,T]` in the sense of Kiselev–Zlatoš: `X ∈ C([0,T]; H^α)`
(through the isometry `X_k ↦ ρ^(k+1) X_k` onto `ℓ²`) and every coordinate satisfies the
Obukhov equation. -/
def KZSol (ρ T : ℝ) (X : ℝ → ℕ → ℝ) : Prop :=
  (∃ Z : ℝ → L2, ContinuousOn Z (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ k, X t k = Z t k / ρ ^ (k + 1)) ∧
  ∀ k, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => X s k) (Xrhs ρ (X t) k) (Icc 0 T) t

/-- The representing curve is an isometry onto `H^α`. -/
lemma Hnorm2_eq {ρ : ℝ} (hρ : 0 < ρ) (z : L2) :
    Hnorm2 ρ (fun j => z j / ρ ^ (j + 1)) = ‖z‖ ^ 2 := by
  unfold Hnorm2
  rw [norm_sq_eq_tsum]
  congr 1; ext k
  field_simp [(pow_pos hρ (k + 1)).ne']

/-- **Equivalence of solution notions.** For `ρ ≥ 1` and `μ = 1/ρ²`, a Kiselev–Zlatoš
solution on `[0,T]` is the same as an `ℓ²`-valued `C¹` solution of `Z' = F_μ Z`. -/
theorem kz_iff {ρ : ℝ} (hρ : 1 ≤ ρ) {T : ℝ} (hT : 0 ≤ T) (X : ℝ → ℕ → ℝ) :
    KZSol ρ T X ↔ ∃ Z : ℝ → L2, (∀ t ∈ Icc 0 T, ∀ k, X t k = Z t k / ρ ^ (k + 1)) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F (1 / ρ ^ 2) (Z t)) (Icc 0 T) t := by
  have hρ0 : 0 < ρ := by linarith
  have hρk : ∀ n : ℕ, ρ ^ n ≠ 0 := fun n => (pow_pos hρ0 n).ne'
  have hμ : 1 / ρ ^ 2 * ρ ^ 2 = 1 := by field_simp
  have hμ0 : 0 ≤ 1 / ρ ^ 2 := by positivity
  have hμ1 : 1 / ρ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hXfun : ∀ (Z : ℝ → L2), (∀ t ∈ Icc 0 T, ∀ k, X t k = Z t k / ρ ^ (k + 1)) →
      ∀ t ∈ Icc 0 T, X t = fun j => Z t j / ρ ^ (j + 1) := fun Z hX t ht =>
    funext fun j => hX t ht j
  constructor
  · rintro ⟨⟨Z, hZc, hX⟩, hXd⟩
    refine ⟨Z, hX, hasDerivWithinAt_of_coord hμ0 hμ1 hT hZc fun k t ht => ?_⟩
    have h := (hXd k t ht).const_mul (ρ ^ (k + 1))
    rw [hXfun Z hX t ht, Xrhs_rescale hρ0 hμ] at h
    have hval : ρ ^ (k + 1) * ((1 / ρ ^ 2 * Z t (k + 1) ^ 2 - prev (Z t) k * Z t k) / ρ ^ (k + 1))
        = F (1 / ρ ^ 2) (Z t) k := by
      rw [F_apply]; field_simp
    rw [hval] at h
    refine h.congr (fun s hs => ?_) ?_
    · rw [hX s hs k]; field_simp
    · rw [hX t ht k]; field_simp
  · rintro ⟨Z, hX, hZ⟩
    refine ⟨⟨Z, fun t ht => (hZ t ht).continuousWithinAt, hX⟩, fun k t ht => ?_⟩
    have h := (hasDerivWithinAt_coord (hZ t ht) k).div_const (ρ ^ (k + 1))
    rw [hXfun Z hX t ht, Xrhs_rescale hρ0 hμ]
    rw [F_apply] at h
    exact h.congr (fun s hs => hX s hs k) (hX t ht k)

/-! ### Main theorem in the Kiselev–Zlatoš formulation -/

/-- **Global well-posedness in `H^α` for data with bounded negative runs, in the
Kiselev–Zlatoš sense.** For `ρ = λ^α ≥ 1`, initial data `X0 ∈ H^α` (that is,
`Σ ρ^(2(k+1)) X0_k² < ∞`) whose runs of consecutive negative coordinates have length `≤ L`,
there is `X` with `X 0 = X0` that is a Kiselev–Zlatoš solution on every `[0,T]`, and any
other such global solution with the same data coincides with it for all `t ≥ 0`. -/
theorem obukhov_KZ_global {ρ : ℝ} (hρ : 1 ≤ ρ) (X0 : ℕ → ℝ)
    (hX0 : Summable (fun k => (ρ ^ (k + 1)) ^ 2 * X0 k ^ 2)) {L : ℕ}
    (hrun : NegRunBound X0 L) :
    ∃ X : ℝ → ℕ → ℝ, X 0 = X0 ∧ (∀ T, 0 ≤ T → KZSol ρ T X) ∧
      ∀ Y : ℝ → ℕ → ℝ, Y 0 = X0 → (∀ T, 0 ≤ T → KZSol ρ T Y) → ∀ t, 0 ≤ t → Y t = X t := by
  have hρ0 : 0 < ρ := by linarith
  have hρk : ∀ n : ℕ, 0 < ρ ^ n := fun n => pow_pos hρ0 n
  have hμ0 : 0 ≤ 1 / ρ ^ 2 := by positivity
  have hμ1 : 1 / ρ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hmem : Memℓp (fun k => ρ ^ (k + 1) * X0 k) 2 := by
    rw [memℓp_two_iff]; simpa [mul_pow] using hX0
  set Z0 : L2 := ⟨fun k => ρ ^ (k + 1) * X0 k, hmem⟩ with hZ0def
  have hrunZ : NegRunBound Z0 L := by
    intro k
    obtain ⟨i, hi, h⟩ := hrun k
    refine ⟨i, hi, h.imp id fun h' => ⟨h'.1, ?_⟩⟩
    show 0 ≤ ρ ^ (k - i + 1) * X0 (k - i)
    exact mul_nonneg (hρk _).le h'.2
  obtain ⟨Z, hZ0, hZ⟩ := global_solution hμ0 hμ1 Z0 hrunZ
  set X : ℝ → ℕ → ℝ := fun t k => Z t k / ρ ^ (k + 1) with hXdef
  have hX0' : X 0 = X0 := by
    funext k
    simp only [hXdef, hZ0, hZ0def]
    show ρ ^ (k + 1) * X0 k / ρ ^ (k + 1) = X0 k
    field_simp [(hρk (k + 1)).ne']
  have hXsol : ∀ T, 0 ≤ T → KZSol ρ T X := fun T hT =>
    (kz_iff hρ hT X).2 ⟨Z, fun t _ k => rfl,
      fun t ht => (hZ t ht.1).mono Icc_subset_Ici_self⟩
  refine ⟨X, hX0', hXsol, fun Y hY0 hYsol t ht => ?_⟩
  obtain ⟨Z', hY, hZ'⟩ := (kz_iff hρ ht Y).1 (hYsol t ht)
  have h0 : Z' 0 = Z 0 := by
    ext k
    have h := hY 0 ⟨le_rfl, ht⟩ k
    rw [hY0] at h
    rw [hZ0]
    show Z' 0 k = ρ ^ (k + 1) * X0 k
    rw [h]; field_simp [(hρk (k + 1)).ne']
  have hEq := unique hμ0 hμ1 hZ' (fun s hs => (hZ s hs.1).mono Icc_subset_Ici_self) h0
    ⟨ht, le_rfl⟩
  funext k
  rw [hY t ⟨ht, le_rfl⟩ k, hEq]

end Obukhov
