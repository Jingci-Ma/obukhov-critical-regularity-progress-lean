import Obukhov.Inflation

/-!
# A Lyapunov functional built from the initial sign pattern

For `Z' = F μ Z` (`Z_k' = μ Z_{k+1}² - Z_{k-1} Z_k`, `0 ≤ μ ≤ 1`) let `r_k` be the length of the
run of negative coordinates of the datum `Z(0)` that ends just before index `k`, and
`β_k = μ^{r_k}`. Then `β_{k+1} = μ β_k` where `Z_k(0) < 0` and `β_{k+1} = 1` where `Z_k(0) ≥ 0`, so

  `d/dt Σ β_k Z_k² = 2 Σ (μ β_k - β_{k+1}) Z_k Z_{k+1}² ≤ 0`,

because the coefficient vanishes on initially negative sites and is `≤ 0` on initially
nonnegative sites, which stay nonnegative.

Main results:
* `lyap_le`: `Σ β_k Z_k(t)²` is nonincreasing on any interval of existence.
* `uniform_bound`, `obukhov_uniform`: if all negative runs of the datum have length `≤ L`,
  then `μ^L ‖Z(t)‖² ≤ ‖Z(0)‖²` for **all** `t ≥ 0` (a time-uniform critical-norm bound).
* `site_bound`, `finset_bound`: for arbitrary data and any solution on `[0,T]`,
  `μ^{r_k} Z_k(t)² ≤ ‖Z(0)‖²`, and the critical norm carried by sites with `r_k ≤ R` is at most
  `μ^{-R/2} ‖Z(0)‖`. A blow-up can only concentrate deep inside long negative runs.
-/

open Set
open scoped InnerProductSpace

noncomputable section

namespace Obukhov

/-- Length of the run of negative coordinates of `z` that ends just before index `k`
(index `0` is preceded by the fixed zero shell). -/
def runLen (z : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if z k < 0 then runLen z k + 1 else 0

lemma runLen_neg {z : ℕ → ℝ} {k : ℕ} (h : z k < 0) : runLen z (k + 1) = runLen z k + 1 := by
  simp [runLen, h]

lemma runLen_of_nonneg {z : ℕ → ℝ} {k : ℕ} (h : 0 ≤ z k) : runLen z (k + 1) = 0 := by
  simp [runLen, not_lt.2 h]

lemma runLen_spec (z : ℕ → ℝ) :
    ∀ k, runLen z k ≤ k ∧ ∀ i < runLen z k, z (k - 1 - i) < 0 := by
  intro k
  induction k with
  | zero => simp [runLen]
  | succ k ih =>
    by_cases h : z k < 0
    · rw [runLen_neg h]
      refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simpa using h
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have h1 := ih.2 i' (by omega)
        have e : k + 1 - 1 - (i' + 1) = k - 1 - i' := by omega
        rw [e]; exact h1
    · rw [runLen_of_nonneg (not_lt.1 h)]
      simp

/-- Under `NegRunBound z L` every run length is `≤ L`. -/
lemma runLen_le {z : ℕ → ℝ} {L : ℕ} (h : NegRunBound z L) (k : ℕ) : runLen z k ≤ L := by
  by_contra hc
  push_neg at hc
  obtain ⟨hk, hneg⟩ := runLen_spec z k
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨i, hi, h1 | ⟨_, h3⟩⟩ := h k'
  · omega
  · have h4 := hneg i (by omega)
    have e : k' + 1 - 1 - i = k' - i := by omega
    rw [e] at h4
    linarith

/-- The weights `β_k = μ^{r_k}`. -/
def wt (μ : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ := μ ^ runLen z k

lemma wt_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (z : ℕ → ℝ) (k : ℕ) : 0 ≤ wt μ z k := pow_nonneg hμ0 _

lemma wt_le_one {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : ℕ → ℝ) (k : ℕ) : wt μ z k ≤ 1 :=
  pow_le_one₀ hμ0 hμ1

lemma abs_wt_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : ℕ → ℝ) (k : ℕ) : |wt μ z k| ≤ 1 := by
  rw [abs_of_nonneg (wt_nonneg hμ0 z k)]; exact wt_le_one hμ0 hμ1 z k

lemma wt_succ_neg {μ : ℝ} {z : ℕ → ℝ} {k : ℕ} (h : z k < 0) :
    wt μ z (k + 1) = μ * wt μ z k := by
  rw [wt, wt, runLen_neg h, pow_succ, mul_comm]

lemma wt_succ_of_nonneg {μ : ℝ} {z : ℕ → ℝ} {k : ℕ} (h : 0 ≤ z k) : wt μ z (k + 1) = 1 := by
  rw [wt, runLen_of_nonneg h, pow_zero]

lemma pow_le_wt {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {z : ℕ → ℝ} {L : ℕ} (h : NegRunBound z L)
    (k : ℕ) : μ ^ L ≤ wt μ z k :=
  pow_le_pow_of_le_one hμ0 hμ1 (runLen_le h k)

/-! ### Multiplication by a weight sequence -/

lemma wmul_memℓp (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2) :
    Memℓp (fun k => β k * z k) 2 := by
  rw [memℓp_two_iff]
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (summable_sq z)
  have h1 : β k ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [hβ k, abs_nonneg (β k)]
  rw [mul_pow]
  nlinarith [sq_nonneg (z k)]

/-- Multiplication by a sequence with values in `[-1, 1]`, as a continuous linear map. -/
def wmul (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun k => β k * z k, wmul_memℓp β hβ z⟩
      map_add' := fun x y => by
        ext k
        show β k * (x + y) k = β k * x k + β k * y k
        rw [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c x => by
        ext k
        show β k * (c • x) k = c * (β k * x k)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1 (fun z => by
      rw [one_mul]
      refine le_of_sq_le_sq' (norm_nonneg _) ?_
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k => ?_)
        ((memℓp_two_iff _).1 (wmul_memℓp β hβ z)) (summable_sq z)
      show (β k * z k) ^ 2 ≤ z k ^ 2
      have h1 : β k ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [hβ k, abs_nonneg (β k)]
      rw [mul_pow]
      nlinarith [sq_nonneg (z k)])

@[simp] lemma wmul_apply (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2) (k : ℕ) :
    wmul β hβ z k = β k * z k := rfl

lemma summable_wsq (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (x y : L2) :
    Summable (fun k => β k * x k * y k) := by
  refine Summable.of_norm_bounded ((summable_sq x).add (summable_sq y)) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := hβ k
  have h2 : |x k| * |y k| ≤ x k ^ 2 + y k ^ 2 := by
    nlinarith [sq_abs (x k), sq_abs (y k), sq_nonneg (|x k| - |y k|)]
  have h3 : |β k| * |x k| * |y k| ≤ 1 * (|x k| * |y k|) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

lemma inner_wmul (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (x y : L2) :
    ⟪wmul β hβ x, y⟫_ℝ = ∑' k, β k * x k * y k := by
  rw [lp.inner_eq_tsum]
  congr 1
  funext k
  simp only [RCLike.inner_apply, conj_trivial, wmul_apply]
  ring

lemma inner_wmul_symm (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (x y : L2) :
    ⟪wmul β hβ x, y⟫_ℝ = ⟪wmul β hβ y, x⟫_ℝ := by
  rw [inner_wmul, inner_wmul]
  congr 1
  funext k
  ring

/-- The weighted energy identity: `⟪β z, F z⟫ = Σ (μ β_k - β_{k+1}) z_k z_{k+1}²`. -/
lemma inner_wmul_F (μ : ℝ) (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2) :
    ⟪wmul β hβ z, F μ z⟫_ℝ = ∑' k, (μ * β k - β (k + 1)) * (z k * z (k + 1) ^ 2) := by
  rw [inner_wmul]
  have hb : ∀ (γ : ℕ → ℝ), (∀ k, |γ k| ≤ 1) →
      Summable (fun k => γ k * (z k * z (k + 1) ^ 2)) := by
    intro γ hγ
    refine Summable.of_norm_bounded ((summable_sq_succ z).mul_left ‖z‖) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (z (k + 1)))]
    have h1 := hγ k
    have h2 := abs_apply_le z k
    have h3 : |z k| * z (k + 1) ^ 2 ≤ ‖z‖ * z (k + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h4 : |γ k| * (|z k| * z (k + 1) ^ 2) ≤ 1 * (|z k| * z (k + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have s1 := hb β hβ
  have s1' := hb (fun k => β (k + 1)) (fun k => hβ (k + 1))
  have s2 : Summable (fun k => β k * (prev z k * z k ^ 2)) := by
    refine Summable.of_norm_bounded ((summable_sq z).mul_left ‖z‖) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (z k))]
    have h1 := hβ k
    have h2 := abs_prev_le (norm_nonneg z) (abs_apply_le z) k
    have h3 : |prev z k| * z k ^ 2 ≤ ‖z‖ * z k ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h4 : |β k| * (|prev z k| * z k ^ 2) ≤ 1 * (|prev z k| * z k ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have e : ∀ k, β k * z k * F μ z k
      = μ * (β k * (z k * z (k + 1) ^ 2)) - β k * (prev z k * z k ^ 2) := by
    intro k; simp only [F_apply]; ring
  simp only [e]
  rw [(s1.mul_left μ).tsum_sub s2, tsum_mul_left, s2.tsum_eq_zero_add]
  simp only [prev_zero, zero_mul, mul_zero, zero_add, prev_succ]
  have e2 : ∀ k, (μ * β k - β (k + 1)) * (z k * z (k + 1) ^ 2)
      = μ * (β k * (z k * z (k + 1) ^ 2)) - β (k + 1) * (z k * z (k + 1) ^ 2) := by
    intro k; ring
  simp only [e2]
  rw [(s1.mul_left μ).tsum_sub s1', tsum_mul_left]

lemma inner_wmul_F_nonpos (μ : ℝ) (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2)
    (hc : ∀ k, (μ * β k - β (k + 1)) * z k ≤ 0) : ⟪wmul β hβ z, F μ z⟫_ℝ ≤ 0 := by
  rw [inner_wmul_F]
  refine tsum_nonpos (fun k => ?_)
  have e : (μ * β k - β (k + 1)) * (z k * z (k + 1) ^ 2)
      = ((μ * β k - β (k + 1)) * z k) * z (k + 1) ^ 2 := by ring
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg (hc k) (sq_nonneg _)

lemma le_inner_wmul_self (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) {c : ℝ} (hc : ∀ k, c ≤ β k)
    (z : L2) : c * ‖z‖ ^ 2 ≤ ⟪wmul β hβ z, z⟫_ℝ := by
  rw [inner_wmul, norm_sq_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_sq z).mul_left c) (summable_wsq β hβ z z)
  nlinarith [mul_nonneg (sub_nonneg.2 (hc k)) (sq_nonneg (z k))]

lemma inner_wmul_self_le (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2) :
    ⟪wmul β hβ z, z⟫_ℝ ≤ ‖z‖ ^ 2 := by
  rw [inner_wmul, norm_sq_eq_tsum]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_wsq β hβ z z) (summable_sq z)
  have h1 := (abs_le.mp (hβ k)).2
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (z k))]

lemma finset_le_inner_wmul_self (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (hβ0 : ∀ k, 0 ≤ β k)
    (z : L2) (S : Finset ℕ) : ∑ k ∈ S, β k * z k ^ 2 ≤ ⟪wmul β hβ z, z⟫_ℝ := by
  rw [inner_wmul]
  have e : ∀ k, β k * z k * z k = β k * z k ^ 2 := fun k => by ring
  simp only [e]
  have hs : Summable (fun k => β k * z k ^ 2) := by
    have := summable_wsq β hβ z z
    simp only [e] at this
    exact this
  exact hs.sum_le_tsum S (fun k _ => mul_nonneg (hβ0 k) (sq_nonneg _))

/-! ### Monotonicity along solutions -/

/-- **The Lyapunov functional is nonincreasing.** For any solution on `[0,T]`,
`Σ_k μ^{r_k} Z_k(t)²` is at most its initial value, where `r_k` is computed from `Z(0)`. -/
theorem lyap_le {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ⟪wmul (wt μ (Z 0)) (abs_wt_le hμ0 hμ1 _) (Z t), Z t⟫_ℝ
      ≤ ⟪wmul (wt μ (Z 0)) (abs_wt_le hμ0 hμ1 _) (Z 0), Z 0⟫_ℝ := by
  set β := wt μ (Z 0) with hβ_def
  set D := wmul β (abs_wt_le hμ0 hμ1 (Z 0)) with hD
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  -- sign preservation, via the cut-off system with a large radius
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  set R := max B 0 + 1 with hR_def
  have hR : 0 < R := by positivity
  have hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (G μ R (Z t)) (Icc 0 T) t := by
    intro t ht
    have hle : ‖Z t‖ ≤ R := (hB t ht).trans (by linarith [le_max_left B 0])
    have hc : cfac R (Z t) = 1 := by
      simp [cfac, max_eq_left hle, hR.ne']
    rw [G_eq, hc, one_pow, one_smul]
    exact hZ t ht
  have hnn : ∀ k, 0 ≤ Z 0 k → ∀ t ∈ Icc 0 T, 0 ≤ Z t k :=
    fun k h0 => coord_nonneg hμ0 hR hT hG k h0
  -- coefficient condition
  have hcoef : ∀ t ∈ Icc 0 T, ∀ k, (μ * β k - β (k + 1)) * Z t k ≤ 0 := by
    intro t ht k
    by_cases hk : Z 0 k < 0
    · rw [hβ_def, wt_succ_neg hk]; simp
    · have hk' := not_lt.1 hk
      rw [hβ_def, wt_succ_of_nonneg hk']
      have h1 : μ * wt μ (Z 0) k ≤ 1 := by
        have := wt_le_one hμ0 hμ1 (Z 0) k
        nlinarith [wt_nonneg hμ0 (Z 0) k]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn k hk' t ht)
  have h := le_mul_exp (y := fun t => ⟪D (Z t), Z t⟫_ℝ)
    (y' := fun t => 2 * ⟪D (Z t), F μ (Z t)⟫_ℝ) (T := T) (c := 0)
    ((D.continuous.comp_continuousOn hZc).inner hZc)
    (fun t ht => by
      have h1 := hZ t (Ico_subset_Icc_self ht)
      have hDZ : HasDerivWithinAt (fun s => D (Z s)) (D (F μ (Z t))) (Icc 0 T) t := by
        have := D.hasFDerivAt.comp_hasDerivWithinAt t h1
        simpa [Function.comp_def] using this
      have h2 := hDZ.inner ℝ h1
      have e : ⟪D (Z t), F μ (Z t)⟫_ℝ + ⟪D (F μ (Z t)), Z t⟫_ℝ
          = 2 * ⟪D (Z t), F μ (Z t)⟫_ℝ := by
        rw [hD, inner_wmul_symm β _ (F μ (Z t)) (Z t)]; ring
      rw [e] at h2
      exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      have := inner_wmul_F_nonpos μ β (abs_wt_le hμ0 hμ1 (Z 0)) (Z t)
        (hcoef t (Ico_subset_Icc_self ht))
      simp only [zero_mul]
      rw [hD]; linarith)
  intro t ht
  have h' := h t ht
  simp only [zero_mul, Real.exp_zero, mul_one] at h'
  exact h'

/-- **Local bound for arbitrary data.** Along any solution on `[0,T]`,
`μ^{r_k} Z_k(t)² ≤ ‖Z(0)‖²` for every index `k`. -/
theorem site_bound {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ k, μ ^ runLen (Z 0) k * Z t k ^ 2 ≤ ‖Z 0‖ ^ 2 := by
  intro t ht k
  have h1 := finset_le_inner_wmul_self (wt μ (Z 0)) (abs_wt_le hμ0 hμ1 _) (wt_nonneg hμ0 _)
    (Z t) {k}
  rw [Finset.sum_singleton] at h1
  exact h1.trans ((lyap_le hμ0 hμ1 hT hZ t ht).trans (inner_wmul_self_le _ _ _))

/-- **Where a blow-up could live.** Along any solution on `[0,T]`, the critical norm carried
by indices whose initial run length is `≤ R` stays below `μ^{-R/2} ‖Z(0)‖`. -/
theorem finset_bound {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) {R : ℕ}
    (S : Finset ℕ) (hS : ∀ k ∈ S, runLen (Z 0) k ≤ R) :
    ∀ t ∈ Icc 0 T, μ ^ R * ∑ k ∈ S, Z t k ^ 2 ≤ ‖Z 0‖ ^ 2 := by
  intro t ht
  have h1 := finset_le_inner_wmul_self (wt μ (Z 0)) (abs_wt_le hμ0 hμ1 _) (wt_nonneg hμ0 _)
    (Z t) S
  have h2 : μ ^ R * ∑ k ∈ S, Z t k ^ 2 ≤ ∑ k ∈ S, wt μ (Z 0) k * Z t k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have : μ ^ R ≤ wt μ (Z 0) k := pow_le_pow_of_le_one hμ0 hμ1 (hS k hk)
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  exact h2.trans (h1.trans ((lyap_le hμ0 hμ1 hT hZ t ht).trans (inner_wmul_self_le _ _ _)))

/-- **Time-uniform critical bound for bounded negative runs.** If the negative runs of the
datum have length `≤ L`, every solution on `[0,∞)` satisfies `μ^L ‖Z(t)‖² ≤ ‖Z(0)‖²`. -/
theorem uniform_bound {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} {L : ℕ}
    (hZ : ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t)
    (hrun : NegRunBound (Z 0) L) : ∀ t, 0 ≤ t → μ ^ L * ‖Z t‖ ^ 2 ≤ ‖Z 0‖ ^ 2 := by
  intro t ht
  have hZ' : ∀ s ∈ Icc 0 t, HasDerivWithinAt Z (F μ (Z s)) (Icc 0 t) s :=
    fun s hs => (hZ s hs.1).mono Icc_subset_Ici_self
  have h1 := le_inner_wmul_self (wt μ (Z 0)) (abs_wt_le hμ0 hμ1 _)
    (pow_le_wt hμ0 hμ1 hrun) (Z t)
  exact h1.trans ((lyap_le hμ0 hμ1 ht hZ' t ⟨ht, le_rfl⟩).trans (inner_wmul_self_le _ _ _))

/-- **Main theorem, strengthened.** Data with negative runs of length `≤ L` have a global
solution whose critical norm stays below `μ^{-L/2} ‖Z0‖` for all time. -/
theorem obukhov_uniform {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (Z0 : L2) {L : ℕ}
    (hrun : NegRunBound Z0 L) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧ (∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) ∧
      ∀ t, 0 ≤ t → μ ^ L * ‖Z t‖ ^ 2 ≤ ‖Z0‖ ^ 2 := by
  obtain ⟨Z, hZ0, hZ⟩ := global_solution hμ0 hμ1 Z0 hrun
  refine ⟨Z, hZ0, hZ, ?_⟩
  have := uniform_bound hμ0 hμ1 hZ (hZ0 ▸ hrun)
  rwa [hZ0] at this

/-! ### Tail energies and the flux identity -/

/-- Weights of the tail energy `T_j = Σ_{k ≥ j} μ^{k-j} z_k²`. -/
def tailWt (μ : ℝ) (j k : ℕ) : ℝ := if j ≤ k then μ ^ (k - j) else 0

lemma abs_tailWt_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (j k : ℕ) : |tailWt μ j k| ≤ 1 := by
  unfold tailWt
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg hμ0 _)]; exact pow_le_one₀ hμ0 hμ1
  · simp

lemma tailWt_coef (μ : ℝ) (j k : ℕ) :
    μ * tailWt μ j k - tailWt μ j (k + 1) = if k + 1 = j then -1 else 0 := by
  unfold tailWt
  by_cases h1 : j ≤ k
  · rw [if_pos h1, if_pos (by omega : j ≤ k + 1), if_neg (by omega : k + 1 ≠ j),
      show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  · by_cases h4 : k + 1 = j
    · rw [if_neg h1, if_pos (by omega : j ≤ k + 1), if_pos h4, show k + 1 - j = 0 by omega]
      simp
    · rw [if_neg h1, if_neg (by omega : ¬ j ≤ k + 1), if_neg h4]
      ring

/-- **Flux identity.** For `j ≥ 1`, `⟪β z, F z⟫ = -z_{j-1} z_j²` with the tail weights at `j`,
i.e. `d/dt Σ_{k≥j} μ^{k-j} Z_k² = -2 Z_{j-1} Z_j²` along solutions. -/
lemma inner_tail_F {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {j : ℕ} (hj : 1 ≤ j) (z : L2) :
    ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) z, F μ z⟫_ℝ = -(z (j - 1) * z j ^ 2) := by
  rw [inner_wmul_F]
  simp only [tailWt_coef]
  have e : ∀ k, (if k + 1 = j then (-1 : ℝ) else 0) * (z k * z (k + 1) ^ 2)
      = if k = j - 1 then -(z (j - 1) * z j ^ 2) else 0 := by
    intro k
    by_cases h : k = j - 1
    · subst h
      rw [if_pos (by omega), if_pos rfl, show j - 1 + 1 = j by omega]
      ring
    · rw [if_neg (by omega), if_neg h]
      ring
  simp only [e]
  exact tsum_ite_eq (j - 1) _

/-- Along any solution on `[0,T]`, the tail energy at `j ≥ 1` has derivative `-2 Z_{j-1} Z_j²`. -/
theorem tail_energy_deriv {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) {j : ℕ} (hj : 1 ≤ j) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt
      (fun s => ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) (Z s), Z s⟫_ℝ)
      (-2 * (Z t (j - 1) * Z t j ^ 2)) (Icc 0 T) t := by
  intro t ht
  set D := wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) with hD
  have h1 := hZ t ht
  have hDZ : HasDerivWithinAt (fun s => D (Z s)) (D (F μ (Z t))) (Icc 0 T) t := by
    have := D.hasFDerivAt.comp_hasDerivWithinAt t h1
    simpa [Function.comp_def] using this
  have h2 := hDZ.inner ℝ h1
  have e : ⟪D (Z t), F μ (Z t)⟫_ℝ + ⟪D (F μ (Z t)), Z t⟫_ℝ = -2 * (Z t (j - 1) * Z t j ^ 2) := by
    rw [hD, inner_wmul_symm _ _ (F μ (Z t)) (Z t), inner_tail_F hμ0 hμ1 hj]
    ring
  rw [e] at h2
  exact h2

/-- If the coordinate just before `j` is initially nonnegative, the tail energy at `j` is
nonincreasing along any solution on `[0,T]`. -/
theorem tail_energy_le {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) {j : ℕ} (hj : 1 ≤ j)
    (h0 : 0 ≤ Z 0 (j - 1)) :
    ∀ t ∈ Icc 0 T, ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) (Z t), Z t⟫_ℝ
      ≤ ⟪wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) (Z 0), Z 0⟫_ℝ := by
  set D := wmul (tailWt μ j) (abs_tailWt_le hμ0 hμ1 j) with hD
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  set R := max B 0 + 1 with hR_def
  have hR : 0 < R := by positivity
  have hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (G μ R (Z t)) (Icc 0 T) t := by
    intro t ht
    have hle : ‖Z t‖ ≤ R := (hB t ht).trans (by linarith [le_max_left B 0])
    have hc : cfac R (Z t) = 1 := by
      simp [cfac, max_eq_left hle, hR.ne']
    rw [G_eq, hc, one_pow, one_smul]
    exact hZ t ht
  have hnn := coord_nonneg hμ0 hR hT hG (j - 1) h0
  have h := le_mul_exp (y := fun t => ⟪D (Z t), Z t⟫_ℝ)
    (y' := fun t => -2 * (Z t (j - 1) * Z t j ^ 2)) (T := T) (c := 0)
    ((D.continuous.comp_continuousOn hZc).inner hZc)
    (fun t ht => (tail_energy_deriv hμ0 hμ1 hZ hj t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      have := hnn t (Ico_subset_Icc_self ht)
      have := mul_nonneg this (sq_nonneg (Z t j))
      simp only [zero_mul]
      linarith)
  intro t ht
  have h' := h t ht
  simp only [zero_mul, Real.exp_zero, mul_one] at h'
  exact h'

end Obukhov
