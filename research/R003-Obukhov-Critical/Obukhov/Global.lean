import Obukhov.Retract
import Obukhov.Energy
import Obukhov.Comparison
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global regularity in the critical space when negative runs are bounded

Main result `global_existence`: if `Z(0) ∈ ℓ²` and every maximal run of consecutive
negative coordinates of `Z(0)` has length at most `L`, then for every `T ≥ 0` the system
`Z' = F_μ Z` (`0 ≤ μ ≤ 1`) has an `ℓ²`-valued solution on `[0,T]` with an explicit bound.
`unique` gives uniqueness, so these solutions patch to one global solution.

Proof idea (all elementary):
* coordinatewise, `y = -Z_k` satisfies `y' ≤ (-Z_{k-1}) y`, hence
  `-Z_k(t) ≤ -Z_k(0) exp(∫₀ᵗ -Z_{k-1})`: nonnegative coordinates stay nonnegative and a
  negative coordinate grows at most like the exponential of the integral of its left
  neighbour's negative part (`coord_le`);
* induction along a run gives `-Z_k ≤ Λ` for all `k` (`run_bound`);
* `d/dt ‖Z‖² = -2(1-μ) Σ Z_k Z_{k+1}^2 ≤ 2 Λ ‖Z‖²` (`l2_bound`);
* to avoid a continuation argument, we solve the radially cut-off system
  `Z' = F_μ(cut_R Z) = c(Z)^2 F_μ Z` (a time change of the true system, so the same
  estimates hold) by Picard–Lindelöf, and choose `R` above the a priori bound.
-/

open Set Metric
open scoped InnerProductSpace NNReal

noncomputable section

namespace Obukhov

/-! ### Coordinates -/

/-- Evaluation of the `k`-th coordinate as a continuous linear map. -/
def coord (k : ℕ) : L2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => z k
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1 (fun z => by simpa [Real.norm_eq_abs] using abs_apply_le z k)

@[simp] lemma coord_apply (k : ℕ) (z : L2) : coord k z = z k := rfl

lemma hasDerivWithinAt_coord {Z : ℝ → L2} {Z' : L2} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Z Z' s t) (k : ℕ) :
    HasDerivWithinAt (fun t => Z t k) (Z' k) s t := by
  have := (coord k).hasFDerivAt.comp_hasDerivWithinAt t h
  simpa [Function.comp_def] using this

/-! ### Runs of negative coordinates and the constants -/

/-- Every maximal run of consecutive negative coordinates of `z` has length `≤ L`:
within `L` steps to the left of any index there is a nonnegative coordinate or the
fixed zero shell. -/
def NegRunBound (z : ℕ → ℝ) (L : ℕ) : Prop :=
  ∀ k, ∃ i ≤ L, k + 1 = i ∨ (i ≤ k ∧ 0 ≤ z (k - i))

/-- `Cn M T 0 = 0`, `Cn M T (j+1) = M exp(T · Cn M T j)`. -/
def Cn (M T : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => M * Real.exp (Cn M T j * T)

lemma Cn_nonneg {M T : ℝ} (hM : 0 ≤ M) : ∀ j, 0 ≤ Cn M T j
  | 0 => le_rfl
  | _ + 1 => mul_nonneg hM (Real.exp_pos _).le

lemma nonneg_runBound {z : ℕ → ℝ} (h : ∀ k, 0 ≤ z k) : NegRunBound z 0 :=
  fun k => ⟨0, le_rfl, Or.inr ⟨Nat.zero_le _, by simpa using h k⟩⟩

lemma finite_runBound {z : ℕ → ℝ} {M : ℕ} (h : ∀ k, M ≤ k → 0 ≤ z k) :
    NegRunBound z M := by
  intro k
  by_cases hk : M ≤ k
  · exact ⟨0, Nat.zero_le _, Or.inr ⟨Nat.zero_le _, by simpa using h k hk⟩⟩
  · exact ⟨k + 1, by omega, Or.inl rfl⟩

lemma isolated_runBound {z : ℕ → ℝ} (h : ∀ k, z (k + 1) < 0 → 0 ≤ z k) :
    NegRunBound z 1 := by
  intro k
  by_cases hk : 0 ≤ z k
  · exact ⟨0, Nat.zero_le _, Or.inr ⟨Nat.zero_le _, by simpa using hk⟩⟩
  · push_neg at hk
    cases k with
    | zero => exact ⟨1, le_rfl, Or.inl rfl⟩
    | succ k => exact ⟨1, le_rfl, Or.inr ⟨by omega, by simpa using h k hk⟩⟩

/-! ### The cut-off field -/

/-- The cut-off vector field `G = F ∘ cut_R`. -/
def G (μ R : ℝ) (z : L2) : L2 := F μ (cut R z)

lemma G_eq (μ R : ℝ) (z : L2) : G μ R z = (cfac R z ^ 2) • F μ z := by
  unfold G cut; rw [F_smul]

lemma F_lip {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {R : ℝ} (hR : 0 ≤ R) (x y : L2)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖F μ x - F μ y‖ ≤ 5 * R * ‖x - y‖ := by
  apply le_of_sq_le_sq' (by positivity)
  have h := F_sub_sq_le μ x y hx hy
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  have hd := sq_nonneg ‖x - y‖
  have hR2 := sq_nonneg R
  have : (12 * μ ^ 2 * R ^ 2 + 3 * R ^ 2 + 3 * R ^ 2) * ‖x - y‖ ^ 2
      ≤ (5 * R * ‖x - y‖) ^ 2 := by
    have : 12 * μ ^ 2 * R ^ 2 ≤ 12 * R ^ 2 := by nlinarith
    nlinarith [mul_nonneg hR2 hd]
  linarith

lemma G_lip {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {R : ℝ} (hR : 0 < R) (x y : L2) :
    ‖G μ R x - G μ R y‖ ≤ 10 * R * ‖x - y‖ := by
  unfold G
  refine (F_lip hμ0 hμ1 hR.le _ _ (norm_cut_le hR x) (norm_cut_le hR y)).trans ?_
  have := cut_lipschitz hR x y
  nlinarith

lemma norm_G_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {R : ℝ} (hR : 0 < R) (z : L2) :
    ‖G μ R z‖ ≤ 4 * R ^ 2 := by
  unfold G
  refine (norm_F_le μ _).trans ?_
  have h := norm_cut_le hR z
  have h0 := norm_nonneg (cut R z)
  rw [abs_of_nonneg hμ0]
  have : ‖cut R z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith

/-- Picard–Lindelöf for the cut-off system: solutions exist on every `[0,T]`. -/
lemma exists_cut_sol {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {R : ℝ} (hR : 0 < R) (Z0 : L2)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : ℝ → L2, α 0 = Z0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt α (G μ R (α t)) (Icc 0 T) t := by
  let L : ℝ≥0 := ⟨4 * R ^ 2, by positivity⟩
  let K : ℝ≥0 := ⟨10 * R, by positivity⟩
  let a : ℝ≥0 := ⟨4 * R ^ 2 * T, by positivity⟩
  have hPL : IsPicardLindelof (fun _ => G μ R) (tmin := 0) (tmax := T)
      ⟨0, ⟨le_rfl, hT⟩⟩ Z0 a 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro x _
      exact norm_G_le hμ0 hμ1 hR x
    · apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm]
      exact G_lip hμ0 hμ1 hR x y
    · simp [L, a, max_eq_left hT]
  obtain ⟨α, h0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, hα⟩

/-! ### A priori estimates for the cut-off system -/

section Apriori

variable {μ R T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hR : 0 < R) (hT : 0 ≤ T)
  {α : ℝ → L2} (hα : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (G μ R (α t)) (Icc 0 T) t)

include hα in
lemma cut_sol_continuousOn : ContinuousOn α (Icc 0 T) :=
  fun t ht => (hα t ht).continuousWithinAt

/-- The clamped time `projIcc`. -/
def pclamp (hT : 0 ≤ T) (u : ℝ) : ℝ := (projIcc 0 T hT u : ℝ)

lemma pclamp_of_mem (hT : 0 ≤ T) {u : ℝ} (hu : u ∈ Icc 0 T) : pclamp hT u = u := by
  simp [pclamp, projIcc_of_mem hT hu]

include hα in
lemma continuous_comp_pclamp : Continuous (fun u => α (pclamp hT u)) :=
  (cut_sol_continuousOn hα).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun u => (projIcc 0 T hT u).2)

/-- The coefficient in the linear inequality for `-Z_k`. -/
def bco (R : ℝ) (hT : 0 ≤ T) (α : ℝ → L2) (k : ℕ) (u : ℝ) : ℝ :=
  -(cfac R (α (pclamp hT u)) ^ 2) * prev (α (pclamp hT u)) k

include hα hR in
lemma continuous_bco (k : ℕ) : Continuous (bco R hT α k) := by
  have hc := continuous_comp_pclamp hT hα
  have h1 : Continuous (fun u => cfac R (α (pclamp hT u))) := (continuous_cfac hR).comp hc
  have h2 : Continuous (fun u => prev (α (pclamp hT u)) k) := by
    cases k with
    | zero => simpa using continuous_const
    | succ k => simpa using (coord k).continuous.comp hc
  exact ((h1.pow 2).neg).mul h2

include hα hμ0 hR in
/-- Coordinatewise comparison: `-Z_k(t) ≤ -Z_k(0) exp(∫₀ᵗ b)`. -/
lemma coord_le (k : ℕ) :
    ∀ t ∈ Icc 0 T, -(α t k) ≤ -(α 0 k) * Real.exp (∫ s in (0 : ℝ)..t, bco R hT α k s) := by
  have hαc := cut_sol_continuousOn hα
  refine le_mul_exp_integral (y := fun t => -(α t k)) (y' := fun t => -(G μ R (α t) k))
    (continuous_bco hR hT hα k) ?_ ?_ ?_
  · exact ((coord k).continuous.comp_continuousOn hαc).neg
  · intro t ht
    exact ((hasDerivWithinAt_coord (hα t (Ico_subset_Icc_self ht)) k).neg).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    have htc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    simp only [bco, pclamp_of_mem hT htc, G_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      F_apply]
    have hs := sq_nonneg (cfac R (α t))
    have hq := mul_nonneg (mul_nonneg hs hμ0) (sq_nonneg (α t (k + 1)))
    nlinarith

include hR in
lemma bco_le (k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hprev : ∀ t ∈ Icc 0 T, -(prev (α t) k) ≤ C) :
    ∀ u ∈ Icc 0 T, bco R hT α k u ≤ C := by
  intro u hu
  simp only [bco, pclamp_of_mem hT hu]
  have h1 := cfac_le_one hR (α u)
  have h0 := (cfac_pos hR (α u)).le
  have hs1 : cfac R (α u) ^ 2 ≤ 1 := by nlinarith
  have hs0 := sq_nonneg (cfac R (α u))
  have hp := hprev u hu
  by_cases hneg : 0 ≤ -(prev (α u) k)
  · nlinarith
  · push_neg at hneg; nlinarith

include hα hμ0 hR hT in
/-- Bound for one coordinate, given a bound for its left neighbour. -/
lemma coord_bound (k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hprev : ∀ t ∈ Icc 0 T, -(prev (α t) k) ≤ C) :
    ∀ t ∈ Icc 0 T, -(α t k) ≤ max (-(α 0 k)) 0 * Real.exp (C * T) := by
  intro t ht
  have h := coord_le hμ0 hR hT hα k t ht
  have hI : ∫ s in (0 : ℝ)..t, bco R hT α k s ≤ C * T := by
    refine (integral_le_mul ht.1 (continuous_bco hR hT hα k) (fun u hu =>
      bco_le hR hT k hC hprev u ⟨hu.1, hu.2.trans ht.2⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left ht.2 hC
  refine h.trans ?_
  have hE := Real.exp_le_exp.2 hI
  have hE0 := Real.exp_pos (∫ s in (0 : ℝ)..t, bco R hT α k s)
  by_cases hy : 0 ≤ -(α 0 k)
  · rw [max_eq_left hy]; exact mul_le_mul_of_nonneg_left hE hy
  · push_neg at hy
    rw [max_eq_right hy.le, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hy.le hE0.le

include hα hμ0 hR hT in
/-- Sign preservation: a nonnegative coordinate stays nonnegative. -/
lemma coord_nonneg (k : ℕ) (h0 : 0 ≤ α 0 k) : ∀ t ∈ Icc 0 T, 0 ≤ α t k := by
  intro t ht
  have h := coord_le hμ0 hR hT hα k t ht
  have := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h0)
    (Real.exp_pos (∫ s in (0 : ℝ)..t, bco R hT α k s)).le
  linarith

include hα hμ0 hR hT in
/-- Induction along runs. -/
lemma run_bound (Z0 : L2) (hZ0 : α 0 = Z0) : ∀ j k,
    (∃ i ≤ j, k + 1 = i ∨ (i ≤ k ∧ 0 ≤ Z0 (k - i))) →
      ∀ t ∈ Icc 0 T, -(α t k) ≤ Cn ‖Z0‖ T j := by
  have hM := norm_nonneg Z0
  have hmax : ∀ k, max (-(α 0 k)) 0 ≤ ‖Z0‖ := fun k => by
    rw [hZ0]
    exact max_le ((neg_le_abs _).trans (abs_apply_le Z0 k)) hM
  intro j
  induction j with
  | zero =>
    intro k ⟨i, hi, h⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rcases h with h | ⟨_, h⟩
    · omega
    · intro t ht
      have := coord_nonneg hμ0 hR hT hα k (by rw [hZ0]; simpa using h) t ht
      simp only [Cn]; linarith
  | succ j ih =>
    intro k ⟨i, hi, h⟩
    have hCj := Cn_nonneg (T := T) hM j
    have hexp : ‖Z0‖ ≤ Cn ‖Z0‖ T (j + 1) := by
      simp only [Cn]
      exact le_mul_of_one_le_right hM (Real.one_le_exp (mul_nonneg hCj hT))
    cases i with
    | zero =>
      rcases h with h | ⟨_, h⟩
      · omega
      · intro t ht
        have := coord_nonneg hμ0 hR hT hα k (by rw [hZ0]; simpa using h) t ht
        have := Cn_nonneg (T := T) hM (j + 1)
        linarith
    | succ i =>
      cases k with
      | zero =>
        intro t ht
        have hb := coord_bound hμ0 hR hT hα 0 le_rfl (fun t _ => by simp) t ht
        simp only [zero_mul, Real.exp_zero, mul_one] at hb
        exact hb.trans ((hmax 0).trans hexp)
      | succ k =>
        have hk : ∃ i' ≤ j, k + 1 = i' ∨ (i' ≤ k ∧ 0 ≤ Z0 (k - i')) := by
          refine ⟨i, by omega, ?_⟩
          rcases h with h | ⟨h1, h2⟩
          · left; omega
          · right; exact ⟨by omega, by simpa using h2⟩
        have hprev : ∀ t ∈ Icc 0 T, -(prev (α t) (k + 1)) ≤ Cn ‖Z0‖ T j := by
          intro t ht; simpa using ih k hk t ht
        intro t ht
        have hb := coord_bound hμ0 hR hT hα (k + 1) hCj hprev t ht
        refine hb.trans ?_
        simp only [Cn]
        exact mul_le_mul_of_nonneg_right (hmax (k + 1)) (Real.exp_pos _).le

include hα hμ0 hμ1 hR in
/-- The critical-norm estimate. -/
lemma l2_bound {Λ : ℝ} (hΛ : 0 ≤ Λ) (hneg : ∀ t ∈ Icc 0 T, ∀ k, -(α t k) ≤ Λ) :
    ∀ t ∈ Icc 0 T, ‖α t‖ ^ 2 ≤ ‖α 0‖ ^ 2 * Real.exp (2 * Λ * t) := by
  have hαc := cut_sol_continuousOn hα
  refine le_mul_exp (y := fun t => ‖α t‖ ^ 2)
    (y' := fun t => 2 * ⟪α t, G μ R (α t)⟫_ℝ) ?_ ?_ ?_
  · exact (continuous_norm.comp_continuousOn hαc).pow 2
  · intro t ht
    exact ((hα t (Ico_subset_Icc_self ht)).norm_sq).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    have htc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    simp only [G_eq, real_inner_smul_right]
    have hI := inner_F_le μ hμ0 hμ1 (α t) hΛ (hneg t htc)
    have h1 := cfac_le_one hR (α t)
    have h0 := (cfac_pos hR (α t)).le
    have hs1 : cfac R (α t) ^ 2 ≤ 1 := by nlinarith
    have hs0 := sq_nonneg (cfac R (α t))
    have hn : 0 ≤ Λ * ‖α t‖ ^ 2 := by positivity
    by_cases hp : 0 ≤ ⟪α t, F μ (α t)⟫_ℝ
    · nlinarith
    · push_neg at hp; nlinarith

end Apriori

/-! ### Main theorems -/

/-- **Global regularity in the critical space for data with bounded negative runs.**
For `0 ≤ μ ≤ 1`, `Z0 ∈ ℓ²` whose negative runs have length `≤ L`, and any `T ≥ 0`,
there is an `ℓ²`-valued `C¹` solution of `Z' = F_μ Z` on `[0,T]` with `Z 0 = Z0`, and
`‖Z t‖ ≤ ‖Z0‖ exp(Λ T)` with `Λ = Cn ‖Z0‖ T L`. -/
theorem global_existence {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (Z0 : L2) {L : ℕ}
    (hrun : NegRunBound Z0 L) {T : ℝ} (hT : 0 ≤ T) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ ‖Z0‖ * Real.exp (Cn ‖Z0‖ T L * T) := by
  set Λ := Cn ‖Z0‖ T L with hΛdef
  have hΛ : 0 ≤ Λ := Cn_nonneg (norm_nonneg Z0) L
  set B := ‖Z0‖ * Real.exp (Λ * T) with hB
  have hB0 : 0 ≤ B := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  set R := B + 1 with hRdef
  have hR : 0 < R := by linarith
  obtain ⟨α, h0, hα⟩ := exists_cut_sol hμ0 hμ1 hR Z0 hT
  have hneg : ∀ t ∈ Icc 0 T, ∀ k, -(α t k) ≤ Λ := fun t ht k =>
    run_bound hμ0 hR hT hα Z0 h0 L k (hrun k) t ht
  have hbd : ∀ t ∈ Icc 0 T, ‖α t‖ ≤ B := by
    intro t ht
    have h := l2_bound hμ0 hμ1 hR hα hΛ hneg t ht
    rw [h0] at h
    apply le_of_sq_le_sq' hB0
    refine h.trans ?_
    rw [hB, mul_pow, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.2
    push_cast
    nlinarith [ht.1, ht.2]
  refine ⟨α, h0, fun t ht => ?_, hbd⟩
  have hc : cut R (α t) = α t := cut_eq_self hR ((hbd t ht).trans (by linarith))
  have := hα t ht
  rwa [G, hc] at this

/-- **Uniqueness** of `ℓ²`-valued solutions on `[0,T]`. -/
theorem unique {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {T : ℝ} {Z W : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hW : ∀ t ∈ Icc 0 T, HasDerivWithinAt W (F μ (W t)) (Icc 0 T) t)
    (h0 : Z 0 = W 0) : EqOn Z W (Icc 0 T) := by
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  have hWc : ContinuousOn W (Icc 0 T) := fun t ht => (hW t ht).continuousWithinAt
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hWc
  set R := max (max C1 C2) 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  let K : ℝ≥0 := ⟨5 * R, by positivity⟩
  have hlip : ∀ t ∈ Ico (0 : ℝ) T,
      LipschitzOnWith K ((fun _ : ℝ => F μ) t) ((fun _ : ℝ => closedBall (0 : L2) R) t) := by
    intro t _
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [mem_closedBall, dist_zero_right] at hx hy
    rw [dist_eq_norm, dist_eq_norm]
    exact F_lip hμ0 hμ1 hR0 x y hx hy
  have hmem : ∀ (V : ℝ → L2), (∀ t ∈ Icc 0 T, ‖V t‖ ≤ max C1 C2) →
      ∀ t ∈ Ico (0 : ℝ) T, V t ∈ (fun _ : ℝ => closedBall (0 : L2) R) t := by
    intro V hV t ht
    simp only [mem_closedBall, dist_zero_right]
    exact (hV t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
  exact ODE_solution_unique_of_mem_Icc_right hlip hZc
    (fun t ht => (hZ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (hmem Z fun t ht => (hC1 t ht).trans (le_max_left _ _)) hWc
    (fun t ht => (hW t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (hmem W fun t ht => (hC2 t ht).trans (le_max_right _ _)) h0

end Obukhov
