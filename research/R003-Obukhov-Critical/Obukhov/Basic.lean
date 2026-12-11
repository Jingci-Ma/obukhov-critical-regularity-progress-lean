import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The inviscid Obukhov dyadic model in critical variables

Original model (Cheskidov–Dai–Palasek sign convention, shells `n ≥ 1`, `X_0 = 0`):
  `X_n' = N_n^α X_{n+1}^2 - N_{n-1}^α X_{n-1} X_n`.
With `Z_n = N_n^α X_n` and `N_n = λ^n`, `μ = λ^{-2α}` this becomes
  `Z_n' = μ Z_{n+1}^2 - Z_{n-1} Z_n`,
and `‖X‖_{H^α} = ‖Z‖_{ℓ²}` (see `Obukhov/Rescale.lean`).

Lean indexing: index `k : ℕ` is shell `k+1`; the left neighbour of index `0` is the
fixed zero shell, encoded by `prev`.
-/

open scoped ENNReal

noncomputable section

namespace Obukhov

/-- The Hilbert space `ℓ²(ℕ; ℝ)`. -/
abbrev L2 := lp (fun _ : ℕ => ℝ) 2

/-- Left neighbour, with the fixed zero shell to the left of index `0`. -/
def prev (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => z k

@[simp] lemma prev_zero (z : ℕ → ℝ) : prev z 0 = 0 := rfl
@[simp] lemma prev_succ (z : ℕ → ℝ) (k : ℕ) : prev z (k + 1) = z k := rfl

/-- The vector field of the rescaled model, on sequences. -/
def Fseq (μ : ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ := μ * z (k + 1) ^ 2 - prev z k * z k

lemma memℓp_two_iff (f : ℕ → ℝ) : Memℓp f 2 ↔ Summable (fun k => f k ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs, sq_abs]

lemma summable_sq (z : L2) : Summable (fun k => z k ^ 2) :=
  (memℓp_two_iff _).1 (lp.memℓp z)

lemma norm_sq_eq_tsum (z : L2) : ‖z‖ ^ 2 = ∑' k, z k ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma abs_apply_le (z : L2) (k : ℕ) : |z k| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) z k

lemma sq_apply_le (z : L2) (k : ℕ) : z k ^ 2 ≤ ‖z‖ ^ 2 := by
  have h := abs_apply_le z k
  have h0 : 0 ≤ |z k| := abs_nonneg _
  nlinarith [sq_abs (z k)]

lemma summable_sq_succ (z : L2) : Summable (fun k => z (k + 1) ^ 2) :=
  (summable_nat_add_iff 1).2 (summable_sq z)

lemma tsum_sq_succ_le (z : L2) : ∑' k, z (k + 1) ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [norm_sq_eq_tsum, (summable_sq z).tsum_eq_zero_add]
  nlinarith [sq_nonneg (z 0)]

lemma summable_sq_prev (z : L2) : Summable (fun k => prev z k ^ 2) := by
  rw [← summable_nat_add_iff 1]
  simpa using summable_sq z

lemma tsum_sq_prev (z : L2) : ∑' k, prev z k ^ 2 = ‖z‖ ^ 2 := by
  rw [norm_sq_eq_tsum, (summable_sq_prev z).tsum_eq_zero_add]
  simp

/-- Domination lemma: a sequence whose squares are dominated by squares of `z`, its
shift and its left neighbour lies in `ℓ²`, with a norm bound. -/
lemma dom_memℓp (z : L2) (g : ℕ → ℝ) {A B C : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B) (_hC : 0 ≤ C)
    (h : ∀ k, g k ^ 2 ≤ A * z (k + 1) ^ 2 + B * z k ^ 2 + C * prev z k ^ 2) :
    Memℓp g 2 := by
  rw [memℓp_two_iff]
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) h ?_
  exact (((summable_sq_succ z).mul_left A).add ((summable_sq z).mul_left B)).add
    ((summable_sq_prev z).mul_left C)

lemma dom_norm_sq (z : L2) (g : ℕ → ℝ) {A B C : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (_hC : 0 ≤ C)
    (h : ∀ k, g k ^ 2 ≤ A * z (k + 1) ^ 2 + B * z k ^ 2 + C * prev z k ^ 2)
    (hg : Memℓp g 2) :
    ‖(⟨g, hg⟩ : L2)‖ ^ 2 ≤ (A + B + C) * ‖z‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  have s1 := (summable_sq_succ z).mul_left A
  have s2 := (summable_sq z).mul_left B
  have s3 := (summable_sq_prev z).mul_left C
  have hle : ∑' k, g k ^ 2 ≤
      ∑' k, (A * z (k + 1) ^ 2 + B * z k ^ 2 + C * prev z k ^ 2) :=
    Summable.tsum_le_tsum h ((memℓp_two_iff g).1 hg) ((s1.add s2).add s3)
  rw [(s1.add s2).tsum_add s3, s1.tsum_add s2, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_sq_prev, ← norm_sq_eq_tsum] at hle
  have := tsum_sq_succ_le z
  have hz := sq_nonneg ‖z‖
  show ∑' k, g k ^ 2 ≤ (A + B + C) * ‖z‖ ^ 2
  nlinarith [mul_le_mul_of_nonneg_left this hA]

lemma le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_self_lt_mul_self hb hc]

lemma Fseq_sq_le (μ : ℝ) (z : L2) (k : ℕ) :
    Fseq μ z k ^ 2 ≤ (2 * μ ^ 2 * ‖z‖ ^ 2) * z (k + 1) ^ 2 + 0 * z k ^ 2
      + (2 * ‖z‖ ^ 2) * prev z k ^ 2 := by
  unfold Fseq
  have h1 := sq_apply_le z (k + 1)
  have h2 := sq_apply_le z k
  have e : (μ * z (k + 1) ^ 2 - prev z k * z k) ^ 2 ≤
      2 * (μ * z (k + 1) ^ 2) ^ 2 + 2 * (prev z k * z k) ^ 2 := by
    nlinarith [sq_nonneg (μ * z (k + 1) ^ 2 + prev z k * z k)]
  have e1 : (μ * z (k + 1) ^ 2) ^ 2 ≤ μ ^ 2 * ‖z‖ ^ 2 * z (k + 1) ^ 2 := by
    have : (μ * z (k + 1) ^ 2) ^ 2 = μ ^ 2 * z (k + 1) ^ 2 * z (k + 1) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg μ))
      (sq_nonneg _)
  have e2 : (prev z k * z k) ^ 2 ≤ ‖z‖ ^ 2 * prev z k ^ 2 := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  nlinarith

lemma Fseq_memℓp (μ : ℝ) (z : L2) : Memℓp (Fseq μ z) 2 :=
  dom_memℓp z _ (by positivity) le_rfl (by positivity) (Fseq_sq_le μ z)

/-- The vector field `F_μ : ℓ² → ℓ²`. -/
def F (μ : ℝ) (z : L2) : L2 := ⟨Fseq μ z, Fseq_memℓp μ z⟩

@[simp] lemma F_apply (μ : ℝ) (z : L2) (k : ℕ) :
    F μ z k = μ * z (k + 1) ^ 2 - prev z k * z k := rfl

lemma norm_F_sq_le (μ : ℝ) (z : L2) : ‖F μ z‖ ^ 2 ≤ (2 * μ ^ 2 + 2) * (‖z‖ ^ 2) ^ 2 := by
  have h := dom_norm_sq z (Fseq μ z) (by positivity) le_rfl (by positivity) (Fseq_sq_le μ z)
    (Fseq_memℓp μ z)
  have : (2 * μ ^ 2 * ‖z‖ ^ 2 + 0 + 2 * ‖z‖ ^ 2) * ‖z‖ ^ 2 = (2 * μ ^ 2 + 2) * (‖z‖ ^ 2) ^ 2 := by
    ring
  exact this ▸ h

lemma norm_F_le (μ : ℝ) (z : L2) : ‖F μ z‖ ≤ (2 * |μ| + 2) * ‖z‖ ^ 2 := by
  apply le_of_sq_le_sq' (by positivity)
  refine (norm_F_sq_le μ z).trans ?_
  have : (2 * μ ^ 2 + 2) ≤ (2 * |μ| + 2) ^ 2 := by nlinarith [sq_abs μ, abs_nonneg μ]
  nlinarith [sq_nonneg (‖z‖ ^ 2)]

/-- Homogeneity: `F (c • z) = c^2 • F z`. -/
lemma F_smul (μ c : ℝ) (z : L2) : F μ (c • z) = (c ^ 2) • F μ z := by
  ext k
  simp only [F_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases k <;> simp [prev] <;> ring

/-- Lipschitz estimate of `F` on a ball of radius `R`. -/
lemma F_sub_sq_le (μ : ℝ) {R : ℝ} (x y : L2) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖F μ x - F μ y‖ ^ 2 ≤ (12 * μ ^ 2 * R ^ 2 + 3 * R ^ 2 + 3 * R ^ 2) * ‖x - y‖ ^ 2 := by
  set d := x - y with hd
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have key : ∀ k, (F μ x - F μ y) k ^ 2 ≤ (12 * μ ^ 2 * R ^ 2) * d (k + 1) ^ 2
      + (3 * R ^ 2) * d k ^ 2 + (3 * R ^ 2) * prev d k ^ 2 := by
    intro k
    have hxk1 := abs_apply_le x (k + 1)
    have hyk1 := abs_apply_le y (k + 1)
    have hyk := abs_apply_le y k
    have hpx : |prev x k| ≤ R := by
      cases k with
      | zero => simpa using hR
      | succ k => simpa using (abs_apply_le x k).trans hx
    have e : (F μ x - F μ y) k = μ * (x (k + 1) + y (k + 1)) * d (k + 1)
        - (prev x k * d k + y k * prev d k) := by
      simp only [lp.coeFn_sub, Pi.sub_apply, F_apply, hd]
      cases k <;> simp [prev] <;> ring
    rw [e]
    have a1 : (μ * (x (k + 1) + y (k + 1)) * d (k + 1)) ^ 2 ≤ 4 * μ ^ 2 * R ^ 2 * d (k + 1) ^ 2 := by
      have : |x (k + 1) + y (k + 1)| ≤ 2 * R := by
        refine (abs_add_le _ _).trans ?_; linarith
      have hs : (x (k + 1) + y (k + 1)) ^ 2 ≤ (2 * R) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have : (μ * (x (k + 1) + y (k + 1)) * d (k + 1)) ^ 2
          = μ ^ 2 * (x (k + 1) + y (k + 1)) ^ 2 * d (k + 1) ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hs (sq_nonneg μ)
      nlinarith [sq_nonneg (d (k + 1))]
    have a2 : (prev x k * d k) ^ 2 ≤ R ^ 2 * d k ^ 2 := by
      rw [mul_pow]
      have : prev x k ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpx 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have a3 : (y k * prev d k) ^ 2 ≤ R ^ 2 * prev d k ^ 2 := by
      rw [mul_pow]
      have : y k ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hyk.trans hy) 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    set a := μ * (x (k + 1) + y (k + 1)) * d (k + 1)
    set b := prev x k * d k
    set c := y k * prev d k
    have : (a - (b + c)) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
      nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
    nlinarith
  have hmem : Memℓp (fun k => (F μ x - F μ y) k) 2 := lp.memℓp _
  have := dom_norm_sq d (fun k => (F μ x - F μ y) k) (by positivity) (by positivity)
    (by positivity) key hmem
  simpa using this

end Obukhov
