import Obukhov.ExposurePhysical

/-!
# Physical-energy obstruction to an arbitrarily deep saturated older plateau

A shell-scale profile with physical amplitude bounded below cannot have a
normalized old tail bounded away from zero at every fixed reverse depth.
This does not constrain translated profiles at sub-physical amplitude.
-/

open Filter Set
open scoped Topology

set_option autoImplicit false

noncomputable section
namespace Obukhov

private lemma plateau_runLen_le (z : ℕ → ℝ) (k : ℕ) : runLen z k ≤ k := by
  induction k with
  | zero => simp [runLen]
  | succ k ih =>
    by_cases h : z k < 0
    · rw [runLen_neg h]
      exact Nat.succ_le_succ ih
    · rw [runLen_of_nonneg (not_lt.mp h)]
      omega

private lemma plateau_weighted_coord {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {t : ℝ} (ht : t ∈ Ico 0 T) (k : ℕ) :
    (Real.sqrt μ)^k*|Z t k| ≤ ‖Z 0‖ := by
  have hD : ∀ s ∈ Icc 0 t, HasDerivWithinAt Z (F μ (Z s)) (Icc 0 t) s :=
    fun s hs => (hZ s ⟨hs.1,hs.2.trans_lt ht.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt ht.2⟩)
  have he := site_bound hμ.le hμ1 ht.1 hD t (right_mem_Icc.mpr ht.1) k
  have hμk := pow_le_pow_of_le_one hμ.le hμ1 (plateau_runLen_le (Z 0) k)
  have hh := (mul_le_mul_of_nonneg_right hμk (sq_nonneg (Z t k))).trans he
  apply le_of_sq_le_sq' (norm_nonneg _)
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hμ.le, sq_abs]
  exact hh

/-- Pointwise depth estimate at a tip whose amplitude is normalized by a
scale `A` with positive physical size. -/
theorem older_plateau_energy_depth {μ T t c A : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (ht : t ∈ Ico 0 T)
    {k d : ℕ} (hd : d ≤ k) (hc : 0 < c) (hA : 0 < A)
    (hSat : c ≤ (Real.sqrt μ)^k*A) :
    |Z t (k-d)| /A ≤ (‖Z 0‖/c)*(Real.sqrt μ)^d := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have h := plateau_weighted_coord hμ hμ1 hZ ht (k-d)
  change r^(k-d)*|Z t (k-d)| ≤ ‖Z 0‖ at h
  have hscale := mul_le_mul_of_nonneg_right h (pow_nonneg hr.le d)
  have he : r^(k-d)*r^d=r^k := by rw [← pow_add,Nat.sub_add_cancel hd]
  have hg : r^k*|Z t (k-d)| ≤ ‖Z 0‖*r^d := by
    rw [← he]
    nlinarith only [hscale]
  have hh := mul_le_mul_of_nonneg_right hSat (abs_nonneg (Z t (k-d)))
  change |Z t (k-d)| /A ≤ (‖Z 0‖/c)*r^d
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ hA hc).mpr
  calc
    |Z t (k-d)| *c = c*|Z t (k-d)| := mul_comm _ _
    _ ≤ r^k*A*|Z t (k-d)| := hh
    _ = (r^k*|Z t (k-d)|)*A := by ring
    _ ≤ (‖Z 0‖*r^d)*A := mul_le_mul_of_nonneg_right hg hA.le

/-- At some fixed old depth, a uniformly positive normalized old plateau
is impossible when the tip is at physical-energy scale. -/
theorem excludes_saturated_older_plateau {μ T c α : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hc : 0 < c) (hα : 0 < α) :
    ∃ d : ℕ, ∀ t ∈ Ico 0 T, ∀ k ≥ d, ∀ A : ℝ, 0 < A →
      c ≤ (Real.sqrt μ)^k*A → |Z t (k-d)| < α*A := by
  let r := Real.sqrt μ
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    simpa using Real.sqrt_lt_sqrt hμ.le hμ1
  have htend : Tendsto (fun d : ℕ => (‖Z 0‖/c)*r^d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul (‖Z 0‖/c)
  obtain ⟨d,hd⟩ := eventually_atTop.1 (htend.eventually (eventually_lt_nhds hα))
  refine ⟨d,fun t ht k hk A hA hSat => ?_⟩
  apply (div_lt_iff₀ hA).mp
  exact (older_plateau_energy_depth hμ hμ1.le hZ ht hk hc hA hSat).trans_lt (hd d le_rfl)

end Obukhov

