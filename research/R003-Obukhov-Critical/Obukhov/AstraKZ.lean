import Obukhov.AstraGlobal

open Set Metric
open scoped NNReal
noncomputable section
namespace Obukhov.Astra

/-- The change of variables and uniqueness step of Obukhov.KZ apply with
the unconditional critical theorem and ρ > 1. -/
theorem KZ_critical {ρ : ℝ} (hr : 1 < ρ) (X0 : ℕ → ℝ)
    (hX0 : Summable (fun k => (ρ ^ (k + 1)) ^ 2 * X0 k ^ 2)) :
    ∃ X : ℝ → ℕ → ℝ, X 0 = X0 ∧ (∀ T, 0 ≤ T → KZSol ρ T X) ∧
      ∀ Y : ℝ → ℕ → ℝ, Y 0 = X0 → (∀ T, 0 ≤ T → KZSol ρ T Y) → ∀ t, 0 ≤ t → Y t = X t := by
  have hρ := hr.le
  have hρ0 : 0 < ρ := by linarith
  have hρk : ∀ n : ℕ, 0 < ρ ^ n := fun n => pow_pos hρ0 n
  have hμ0 : 0 ≤ 1 / ρ ^ 2 := by positivity
  have hμ1 : 1 / ρ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hmem : Memℓp (fun k => ρ ^ (k + 1) * X0 k) 2 := by
    rw [memℓp_two_iff]; simpa [mul_pow] using hX0
  set Z0 : L2 := ⟨fun k => ρ ^ (k + 1) * X0 k, hmem⟩ with hZ0def
  have hμp : 0 < 1 / ρ ^ 2 := by positivity
  have hμm : 1 / ρ ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  obtain ⟨Z, hZ0, hZ⟩ := global_critical hμp hμm Z0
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

end Obukhov.Astra
