import Obukhov.Global

/-!
# Back to the original Obukhov variables

Original model, Lean index `k` = shell `k+1`, with `N_{k+1}^α = ρ^(k+1)` (`ρ = λ^α > 0`):
  `X_k' = ρ^(k+1) X_{k+1}^2 - ρ^k X_{k-1} X_k`, where the last term is `0` for `k = 0`
(fixed zero shell). This is equation (85) of Cheskidov–Dai–Palasek (arXiv:2609.26790)
with `N_k = λ^k`, and the Kiselev–Zlatoš Obukhov model up to `X ↦ -X` and an index shift.
The critical space is `H^α`: `‖X‖² = Σ ρ^(2(k+1)) X_k²`.
-/

open Set

noncomputable section

namespace Obukhov

/-- Right-hand side of the original Obukhov model. -/
def Xrhs (ρ : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ρ ^ (k + 1) * x (k + 1) ^ 2 - prev (fun j => ρ ^ (j + 1) * x j) k * x k

/-- The `H^α` weight. -/
def Hnorm2 (ρ : ℝ) (x : ℕ → ℝ) : ℝ := ∑' k, (ρ ^ (k + 1)) ^ 2 * x k ^ 2

/-- Pointwise identity behind the change of variables `Z_k = ρ^(k+1) X_k`. -/
lemma Xrhs_rescale {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : μ * ρ ^ 2 = 1) (z : ℕ → ℝ) (k : ℕ) :
    Xrhs ρ (fun j => z j / ρ ^ (j + 1)) k
      = (μ * z (k + 1) ^ 2 - prev z k * z k) / ρ ^ (k + 1) := by
  have hρk : ∀ n : ℕ, ρ ^ n ≠ 0 := fun n => pow_ne_zero _ hρ.ne'
  cases k with
  | zero =>
    simp only [Xrhs, prev_zero, zero_mul, sub_zero]
    field_simp
    linear_combination (-(z (0 + 1)) ^ 2 * ρ ^ 2) * hμ
  | succ k =>
    simp only [Xrhs, prev_succ]
    field_simp
    linear_combination (-(ρ ^ (k + 1 + 1)) ^ 2 * z (k + 1 + 1) ^ 2) * hμ

/-- **Global regularity for the original Obukhov model in `H^α` for data with bounded
negative runs.** Let `ρ ≥ 1` (i.e. `λ^α ≥ 1`), `X0` with `Σ ρ^(2(k+1)) X0_k² < ∞`, and
assume every run of consecutive negative `X0_k` has length `≤ L`. Then for every `T ≥ 0`
there is a solution on `[0,T]`, given by `X_k(t) = Z_k(t) / ρ^(k+1)` with `Z` an
`ℓ²`-valued `C¹` curve (so `X ∈ C¹([0,T]; H^α)`), satisfying the equations
coordinatewise, with `Σ ρ^(2(k+1)) X_k(t)² = ‖Z t‖²` bounded on `[0,T]`. -/
theorem obukhov_global {ρ : ℝ} (hρ : 1 ≤ ρ) (X0 : ℕ → ℝ)
    (hX0 : Summable (fun k => (ρ ^ (k + 1)) ^ 2 * X0 k ^ 2)) {L : ℕ}
    (hrun : NegRunBound X0 L) {T : ℝ} (hT : 0 ≤ T) :
    ∃ Z : ℝ → L2,
      (∀ k, Z 0 k / ρ ^ (k + 1) = X0 k) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F (1 / ρ ^ 2) (Z t)) (Icc 0 T) t) ∧
      (∀ k, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Z s k / ρ ^ (k + 1))
          (Xrhs ρ (fun j => Z t j / ρ ^ (j + 1)) k) (Icc 0 T) t) ∧
      (∀ t, Hnorm2 ρ (fun j => Z t j / ρ ^ (j + 1)) = ‖Z t‖ ^ 2) ∧
      ∃ C, ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ C := by
  have hρ0 : 0 < ρ := by linarith
  have hρk : ∀ n : ℕ, 0 < ρ ^ n := fun n => pow_pos hρ0 n
  set μ := 1 / ρ ^ 2 with hμdef
  have hμ : μ * ρ ^ 2 = 1 := by rw [hμdef]; field_simp
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμdef, div_le_one (by positivity)]; nlinarith
  -- the initial datum in `ℓ²`
  have hmem : Memℓp (fun k => ρ ^ (k + 1) * X0 k) 2 := by
    rw [memℓp_two_iff]; simpa [mul_pow] using hX0
  set Z0 : L2 := ⟨fun k => ρ ^ (k + 1) * X0 k, hmem⟩
  have hrunZ : NegRunBound Z0 L := by
    intro k
    obtain ⟨i, hi, h⟩ := hrun k
    refine ⟨i, hi, h.imp id fun h' => ⟨h'.1, ?_⟩⟩
    show 0 ≤ ρ ^ (k - i + 1) * X0 (k - i)
    exact mul_nonneg (hρk _).le h'.2
  obtain ⟨Z, hZ0, hZ, hbd⟩ := global_existence hμ0 hμ1 Z0 hrunZ hT
  refine ⟨Z, ?_, hZ, ?_, ?_, ⟨_, hbd⟩⟩
  · intro k
    rw [hZ0]
    show ρ ^ (k + 1) * X0 k / ρ ^ (k + 1) = X0 k
    field_simp [(hρk (k + 1)).ne']
  · intro k t ht
    have h := (hasDerivWithinAt_coord (hZ t ht) k).div_const (ρ ^ (k + 1))
    rw [Xrhs_rescale hρ0 hμ]
    simpa using h
  · intro t
    unfold Hnorm2
    rw [norm_sq_eq_tsum]
    congr 1; ext k
    field_simp [(hρk (k + 1)).ne']

end Obukhov
