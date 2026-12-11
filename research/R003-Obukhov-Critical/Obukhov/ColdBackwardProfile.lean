import Obukhov.OlderExposure

/-!
# Exact cold-ahead profile with an infinite old chain

Here index zero is the active tip and index `n+1` is one shell farther
backward. The forward shells past the tip are identically zero. This exact
profile is **not** in the critical space and is not an Obukhov half-line
counterexample: the fixed left boundary is absent.
-/

open Filter
open scoped Topology

set_option autoImplicit false

noncomputable section
namespace Obukhov

/-- Distance-backward coefficients of a cold-ahead Riccati profile. -/
def coldBackwardCoeff (μ : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.sqrt μ
  | 1 => 1
  | n+2 => 1 + μ * coldBackwardCoeff μ n ^ 2 / coldBackwardCoeff μ (n+1)

theorem coldBackwardCoeff_two {μ : ℝ} (hμ : 0 < μ) : coldBackwardCoeff μ 2 = 2 := by
  have hs : (Real.sqrt μ)^2 = μ := Real.sq_sqrt hμ.le
  norm_num [coldBackwardCoeff]
  rw [hs]
  field_simp [hμ.ne']
  norm_num

/-- For `μ ≤ 1/4` all old coefficients stay in a compact positive interval.
This ensures the exact construction can be prolonged to arbitrary old depth. -/
theorem coldBackwardCoeff_bounds {μ : ℝ} (hμ : 0 < μ) (hμq : μ ≤ 1/4) :
    ∀ n : ℕ, 1 ≤ n → 1 ≤ coldBackwardCoeff μ n ∧ coldBackwardCoeff μ n ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · norm_num [coldBackwardCoeff]
    rcases n with _ | n
    · norm_num [coldBackwardCoeff_two hμ]
    have h₀ := ih (n+1) (by omega) (by omega)
    have h₁ := ih (n+2) (by omega) (by omega)
    have hsq : (coldBackwardCoeff μ (n+1))^2 ≤ 4 := by
      nlinarith [sq_nonneg (2-coldBackwardCoeff μ (n+1))]
    have hmul : μ * coldBackwardCoeff μ (n+1)^2 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hsq hμ.le
      linarith
    change 1 ≤ 1+μ*coldBackwardCoeff μ (n+1)^2/coldBackwardCoeff μ (n+2) ∧
      1+μ*coldBackwardCoeff μ (n+1)^2/coldBackwardCoeff μ (n+2) ≤ 2
    have hp : 0 < coldBackwardCoeff μ (n+2) := lt_of_lt_of_le zero_lt_one h₁.1
    exact ⟨by linarith [div_nonneg (mul_nonneg hμ.le (sq_nonneg (coldBackwardCoeff μ (n+1)))) hp.le],
      by linarith [(div_le_one hp).mpr (hmul.trans h₁.1)]⟩

/-- Time-dependent upstream magnitudes in the reverse coordinate. -/
def coldBackward (μ T : ℝ) (t : ℝ) (n : ℕ) : ℝ := coldBackwardCoeff μ n / (T-t)

private lemma coldBackward_deriv_simple {μ T t : ℝ} (ht : t < T) (n : ℕ) :
    HasDerivAt (fun s => coldBackward μ T s n) (coldBackwardCoeff μ n/(T-t)^2) t := by
  unfold coldBackward
  have h := (hasDerivAt_const t (coldBackwardCoeff μ n)).div
    ((hasDerivAt_const t T).sub (hasDerivAt_id t)) (sub_ne_zero.mpr ht.ne')
  simpa using h

/-- Exact Riccati equation at the active tip (pressure from the cold forward
side is zero). -/
theorem coldBackward_tip {μ T t : ℝ} (ht : t < T) :
    HasDerivAt (fun s => coldBackward μ T s 0)
      (coldBackward μ T t 1*coldBackward μ T t 0) t := by
  convert coldBackward_deriv_simple (μ := μ) ht 0 using 1
  unfold coldBackward
  rw [show coldBackwardCoeff μ 1 = 1 by rfl]
  field_simp [sub_ne_zero.mpr ht.ne']

/-- Exact old-shell equations at every depth. -/
theorem coldBackward_old {μ T t : ℝ} (hμ : 0 < μ) (hμq : μ ≤ 1/4) (ht : t < T) (n : ℕ) :
    HasDerivAt (fun s => coldBackward μ T s (n+1))
      (coldBackward μ T t (n+2)*coldBackward μ T t (n+1)-μ*coldBackward μ T t n^2) t := by
  have hp : 0 < coldBackwardCoeff μ (n+1) :=
    zero_lt_one.trans_le (coldBackwardCoeff_bounds hμ hμq _ (by omega)).1
  have hc : coldBackwardCoeff μ (n+2) * coldBackwardCoeff μ (n+1) -
      μ*coldBackwardCoeff μ n^2 = coldBackwardCoeff μ (n+1) := by
    rw [show coldBackwardCoeff μ (n+2) = 1+μ*coldBackwardCoeff μ n^2/coldBackwardCoeff μ (n+1)
      by rfl,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    ring
  convert coldBackward_deriv_simple (μ := μ) ht (n+1) using 1
  unfold coldBackward
  calc
    _ = (coldBackwardCoeff μ (n+2)*coldBackwardCoeff μ (n+1)-μ*coldBackwardCoeff μ n^2)/(T-t)^2 :=
      by field_simp [sub_ne_zero.mpr ht.ne']
    _ = _ := by rw [hc]

/-- The full cold-ahead example has the exact local ratio of the older
shell to the active tip, saturating the angular charge coefficient. -/
theorem coldBackward_sharp_ratio {μ T t : ℝ} (hμ : 0 < μ) :
    coldBackward μ T t 1 = Real.sqrt μ*coldBackward μ T t 0 ∧
      coldBackward μ T t 2 = 2*Real.sqrt μ*coldBackward μ T t 0 := by
  have hs := (Real.sqrt_pos.mpr hμ).ne'
  have h₁ : coldBackwardCoeff μ 1 = 1 := rfl
  have h₀ : coldBackwardCoeff μ 0 = 1/Real.sqrt μ := rfl
  unfold coldBackward
  rw [h₀,h₁,coldBackwardCoeff_two hμ]
  constructor <;> field_simp [hs]

/-- The profile has infinitely many old modes bounded away from zero,
so it is outside the critical space at every time before its singularity. -/
theorem coldBackward_not_summable_sq {μ T t : ℝ} (hμ : 0 < μ) (hμq : μ ≤ 1/4)
    (ht : t < T) : ¬ Summable (fun n => coldBackward μ T t n^2) := by
  intro hs
  let c : ℝ := 1/(T-t)
  have hc : 0 < c := one_div_pos.mpr (sub_pos.mpr ht)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (eventually_lt_nhds (show 0 < c^2 from sq_pos_of_pos hc)))
  have hlo := (coldBackwardCoeff_bounds hμ hμq (N+1) (by omega)).1
  have hAbs : c ≤ coldBackward μ T t (N+1) :=
    div_le_div_of_nonneg_right hlo (sub_nonneg.mpr ht.le)
  have hsq := pow_le_pow_left₀ hc.le hAbs 2
  exact (not_lt_of_ge hsq) (hN (N+1) (Nat.le_succ _))

end Obukhov

