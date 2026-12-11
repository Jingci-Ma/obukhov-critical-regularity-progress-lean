import Obukhov.KZ

/-!
# Unbounded norm inflation from one long negative run

Rescaled Obukhov system `Z_k' = μ Z_{k+1}² - Z_{k-1} Z_k` on `ℓ²` (`F μ`), `0 ≤ μ < 1`.

* `run_inflation`: if the datum equals `-a` on `L` consecutive shells and the solution stays
  in the ball of radius `M` in `ℓ²` up to the Riccati time `1/((1-μ)a)`, then
  `(1-μ) a (L-2) < 187 M`. Proof: a weighted energy for the deviation from the Riccati
  (Besov) solution `w(t) = a/(1-(1-μ)at)`, with weights `exp(2·dist to the run's ends)`,
  and Gronwall; the middle of the run must follow `w` until `w = 4M`.
* `unbounded_inflation`: for every `M` there is a datum of norm `≤ 1` (one negative run)
  whose solution exists globally and leaves the ball of radius `M`. So there is no bound
  `sup_t ‖Z(t)‖ ≤ Φ(‖Z(0)‖)` in the critical space.
-/

open Set Finset

namespace Obukhov

lemma two_mul_le_of_abs_le {α u q K : ℝ} (h : |α| ≤ K) :
    2 * α * u * q ≤ K * (u ^ 2 + q ^ 2) := by
  have h1 := abs_le.mp h
  nlinarith [mul_nonneg (by linarith : 0 ≤ K - α) (sq_nonneg (u + q)),
    mul_nonneg (by linarith : 0 ≤ K + α) (sq_nonneg (u - q))]

lemma abs_prev_le {z : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hz : ∀ k, |z k| ≤ M) (k : ℕ) :
    |prev z k| ≤ M := by
  cases k with
  | zero => simpa [prev] using hM
  | succ k => simpa [prev] using hz k

/-- Pointwise estimate behind the weighted energy. -/
lemma key_bound {μ M Zp Z0 Z1 W : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M)
    (hp : |Zp| ≤ M) (h1 : |Z1| ≤ M) (hW0 : 0 ≤ W) (hW : W ≤ 4 * M) :
    2 * (Z0 + W) * (μ * Z1 ^ 2 - Zp * Z0 + (1 - μ) * W ^ 2)
      ≤ 11 * M * ((Zp + W) ^ 2 + (Z0 + W) ^ 2 + (Z1 + W) ^ 2) := by
  have e : 2 * (Z0 + W) * (μ * Z1 ^ 2 - Zp * Z0 + (1 - μ) * W ^ 2)
      = 2 * (μ * (Z1 - W)) * (Z0 + W) * (Z1 + W) + 2 * (-Zp) * (Z0 + W) * (Z0 + W)
        + 2 * W * (Z0 + W) * (Zp + W) := by ring
  have hx : |Z1 - W| ≤ 5 * M := by
    have := abs_le.mp h1
    rw [abs_le]; constructor <;> linarith
  have b1 : |μ * (Z1 - W)| ≤ 5 * M := by
    calc |μ * (Z1 - W)| = μ * |Z1 - W| := by rw [abs_mul, abs_of_nonneg hμ0]
      _ ≤ 1 * (5 * M) := mul_le_mul hμ1 hx (abs_nonneg _) zero_le_one
      _ = 5 * M := one_mul _
  have b2 : |-Zp| ≤ M := by rwa [abs_neg]
  have b3 : |W| ≤ 4 * M := by rw [abs_of_nonneg hW0]; exact hW
  have t1 := two_mul_le_of_abs_le (u := Z0 + W) (q := Z1 + W) b1
  have t2 := two_mul_le_of_abs_le (u := Z0 + W) (q := Z0 + W) b2
  have t3 := two_mul_le_of_abs_le (u := Z0 + W) (q := Zp + W) b3
  rw [e]
  nlinarith [mul_nonneg hM (sq_nonneg (Zp + W)), mul_nonneg hM (sq_nonneg (Z0 + W)),
    mul_nonneg hM (sq_nonneg (Z1 + W))]

/-- The Riccati (Besov) amplitude `w(t) = a / (1 - (1-μ) a t)`. -/
noncomputable def ric (μ a t : ℝ) : ℝ := a / (1 - (1 - μ) * a * t)

lemma hasDerivAt_ric {μ a t : ℝ} (h : 1 - (1 - μ) * a * t ≠ 0) :
    HasDerivAt (ric μ a) ((1 - μ) * ric μ a t ^ 2) t := by
  have h1 : HasDerivAt (fun s => 1 - (1 - μ) * a * s) (-((1 - μ) * a)) t := by
    simpa using ((hasDerivAt_id t).const_mul ((1 - μ) * a)).const_sub 1
  have h2 := (h1.inv h).const_mul a
  have hf : ric μ a = fun s => a * (1 - (1 - μ) * a * s)⁻¹ := by
    funext s; simp [ric, div_eq_mul_inv]
  have hv : (1 - μ) * ric μ a t ^ 2 = a * (- -((1 - μ) * a) / (1 - (1 - μ) * a * t) ^ 2) := by
    simp only [ric]; field_simp
  rw [hv, hf]
  exact h2

lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

/-- **Norm inflation along one negative run.** -/
theorem run_inflation {μ a M : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (ha : 0 < a) {m L : ℕ}
    (hL : 1 ≤ L) {Z : ℝ → L2}
    (hZ : ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t)
    (hZ0 : ∀ j < L, Z 0 (m + j) = -a)
    (hM : ∀ t, 0 ≤ t → t < 1 / ((1 - μ) * a) → ‖Z t‖ ≤ M) :
    (1 - μ) * a * ((L : ℝ) - 2) < 187 * M := by
  have hμ' : 0 < 1 - μ := by linarith
  have haM : a ≤ M := by
    have h0 := hM 0 le_rfl (by positivity)
    have h1 := abs_apply_le (Z 0) (m + 0)
    rw [hZ0 0 (by omega), abs_neg, abs_of_pos ha] at h1
    linarith
  have hM0 : 0 < M := ha.trans_le haM
  obtain ⟨ts, hts⟩ : ∃ ts : ℝ, ts = (1 - a / (4 * M)) / ((1 - μ) * a) := ⟨_, rfl⟩
  have hts_eq : (1 - μ) * a * ts = 1 - a / (4 * M) := by rw [hts]; field_simp
  have hden : ∀ t, t ≤ ts → a / (4 * M) ≤ 1 - (1 - μ) * a * t := by
    intro t ht
    have : (1 - μ) * a * t ≤ (1 - μ) * a * ts := mul_le_mul_of_nonneg_left ht (by positivity)
    linarith
  have hq : a / (4 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hq0 : 0 < a / (4 * M) := by positivity
  have hts0 : 0 ≤ ts := by rw [hts]; exact div_nonneg (by linarith) (by positivity)
  have htsR : ts < 1 / ((1 - μ) * a) := by
    rw [hts]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hpos : ∀ t, t ≤ ts → 0 < 1 - (1 - μ) * a * t :=
    fun t ht => lt_of_lt_of_le hq0 (hden t ht)
  have hw0 : ∀ t, t ≤ ts → 0 ≤ ric μ a t := fun t ht => div_nonneg ha.le (hpos t ht).le
  have hw4 : ∀ t, t ≤ ts → ric μ a t ≤ 4 * M := by
    intro t ht
    unfold ric
    rw [div_le_iff₀ (hpos t ht)]
    have h1 := hden t ht
    have e : 4 * M * (a / (4 * M)) = a := by field_simp
    nlinarith
  have hwts : ric μ a ts = 4 * M := by
    unfold ric; rw [hts_eq, sub_sub_cancel]; field_simp
  have hZb : ∀ t ∈ Icc 0 ts, ∀ k, |Z t k| ≤ M := fun t ht k =>
    (abs_apply_le _ _).trans (hM t ht.1 (ht.2.trans_lt htsR))
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  -- the deviation from the Riccati solution, its weights and the weighted energy
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ → ℝ, ∀ j t, u j t = Z t (m + j) + ric μ a t :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨u', hu'_def⟩ : ∃ u' : ℕ → ℝ → ℝ, ∀ j t, u' j t =
      μ * Z t (m + j + 1) ^ 2 - prev (Z t) (m + j) * Z t (m + j) + (1 - μ) * ric μ a t ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ → ℕ, ∀ j, d j = min (j + 1) (n + 1 - j) := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℕ → ℝ, ∀ j, ρ j = Real.exp (2 * (d j : ℝ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ → ℝ, ∀ t, Q t = ∑ j ∈ range (n + 1), ρ j * u j t ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by rw [hρ_def]; exact (Real.exp_pos _).le
  have hρstep : ∀ j k, (d j : ℝ) ≤ d k + 1 → ρ j ≤ 8 * ρ k := by
    intro j k hjk
    calc ρ j ≤ Real.exp (2 + 2 * (d k : ℝ)) := by
          rw [hρ_def]; exact Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 2 * ρ k := by rw [Real.exp_add, hρ_def]
      _ ≤ 8 * ρ k := mul_le_mul_of_nonneg_right exp_two_le_eight (hρ0 k)
  have hu : ∀ j, ∀ t ∈ Icc 0 ts, HasDerivWithinAt (u j) (u' j t) (Ici 0) t := by
    intro j t ht
    have h1 := hasDerivWithinAt_coord (hZ t ht.1) (m + j)
    have h2 := (hasDerivAt_ric (μ := μ) (a := a) (hpos t ht.2).ne').hasDerivWithinAt
      (s := Ici 0)
    have hf : u j = fun t => Z t (m + j) + ric μ a t := funext (hu_def j)
    rw [hf, hu'_def]
    exact h1.add h2
  have hQ : ∀ t ∈ Icc 0 ts,
      HasDerivWithinAt Q (∑ j ∈ range (n + 1), ρ j * (2 * u j t * u' j t)) (Ici 0) t := by
    intro t ht
    have h := HasDerivWithinAt.fun_sum (u := range (n + 1))
      (fun j _ => ((hu j t ht).pow 2).const_mul (ρ j))
    have hf : Q = fun y => ∑ j ∈ range (n + 1), ρ j * u j y ^ 2 := funext hQ_def
    rw [hf]
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    norm_num
  -- the derivative bound
  have hQn : ∀ t, 0 ≤ Q t := fun t => by
    rw [hQ_def]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hρ0 j) (sq_nonneg _)
  have hQ' : ∀ t ∈ Icc 0 ts,
      ∑ j ∈ range (n + 1), ρ j * (2 * u j t * u' j t) ≤ 187 * M * Q t + 4400 * M ^ 3 := by
    intro t ht
    have hz := hZb t ht
    have hzp := abs_prev_le hM0.le hz
    have hW0 := hw0 t ht.2
    have hW4 := hw4 t ht.2
    have h25 : ∀ x : ℝ, |x| ≤ M → (x + ric μ a t) ^ 2 ≤ 25 * M ^ 2 := by
      intro x hx
      have := abs_le.mp hx
      nlinarith
    have hQt := hQn t
    have step1 : ∑ j ∈ range (n + 1), ρ j * (2 * u j t * u' j t)
        ≤ ∑ j ∈ range (n + 1), 11 * M * (ρ j * (prev (Z t) (m + j) + ric μ a t) ^ 2
            + ρ j * u j t ^ 2 + ρ j * (Z t (m + j + 1) + ric μ a t) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      have := key_bound (Z0 := Z t (m + j)) hμ0 hμ1.le hM0.le (hzp (m + j)) (hz (m + j + 1))
        hW0 hW4
      have h' := mul_le_mul_of_nonneg_left this (hρ0 j)
      rw [hu_def, hu'_def]
      nlinarith [h']
    -- lower neighbours
    have hp : ∑ j ∈ range (n + 1), ρ j * (prev (Z t) (m + j) + ric μ a t) ^ 2
        ≤ 8 * Q t + 200 * M ^ 2 := by
      rw [Finset.sum_range_succ']
      have hb : ρ 0 * (prev (Z t) (m + 0) + ric μ a t) ^ 2 ≤ 8 * (25 * M ^ 2) := by
        have hρ : ρ 0 = Real.exp 2 := by rw [hρ_def, hd_def]; norm_num
        rw [hρ]
        exact mul_le_mul exp_two_le_eight (h25 _ (hzp _)) (sq_nonneg _) (by norm_num)
      have hs : ∑ i ∈ range n, ρ (i + 1) * (prev (Z t) (m + (i + 1)) + ric μ a t) ^ 2
          ≤ 8 * Q t := by
        calc ∑ i ∈ range n, ρ (i + 1) * (prev (Z t) (m + (i + 1)) + ric μ a t) ^ 2
            ≤ ∑ i ∈ range n, 8 * (ρ i * u i t ^ 2) := by
              apply Finset.sum_le_sum
              intro i hi
              rw [Finset.mem_range] at hi
              have hd : (d (i + 1) : ℝ) ≤ d i + 1 := by
                have : d (i + 1) ≤ d i + 1 := by rw [hd_def, hd_def]; omega
                exact_mod_cast this
              have := mul_le_mul_of_nonneg_right (hρstep _ _ hd) (sq_nonneg (u i t))
              have e : prev (Z t) (m + (i + 1)) = Z t (m + i) := rfl
              rw [e, ← hu_def]
              linarith
          _ = 8 * ∑ i ∈ range n, ρ i * u i t ^ 2 := by rw [Finset.mul_sum]
          _ ≤ 8 * Q t := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [hQ_def, Finset.sum_range_succ]
              linarith [mul_nonneg (hρ0 n) (sq_nonneg (u n t))]
      linarith
    -- upper neighbours
    have hqq : ∑ j ∈ range (n + 1), ρ j * (Z t (m + j + 1) + ric μ a t) ^ 2
        ≤ 8 * Q t + 200 * M ^ 2 := by
      rw [Finset.sum_range_succ]
      have hb : ρ n * (Z t (m + n + 1) + ric μ a t) ^ 2 ≤ 8 * (25 * M ^ 2) := by
        have hρ : ρ n = Real.exp 2 := by
          rw [hρ_def, hd_def]
          have : min (n + 1) (n + 1 - n) = 1 := by omega
          rw [this]; norm_num
        rw [hρ]
        exact mul_le_mul exp_two_le_eight (h25 _ (hz _)) (sq_nonneg _) (by norm_num)
      have hs : ∑ j ∈ range n, ρ j * (Z t (m + j + 1) + ric μ a t) ^ 2 ≤ 8 * Q t := by
        calc ∑ j ∈ range n, ρ j * (Z t (m + j + 1) + ric μ a t) ^ 2
            ≤ ∑ j ∈ range n, 8 * (ρ (j + 1) * u (j + 1) t ^ 2) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_range] at hj
              have hd : (d j : ℝ) ≤ d (j + 1) + 1 := by
                have : d j ≤ d (j + 1) + 1 := by rw [hd_def, hd_def]; omega
                exact_mod_cast this
              have := mul_le_mul_of_nonneg_right (hρstep _ _ hd) (sq_nonneg (u (j + 1) t))
              have e : Z t (m + j + 1) = Z t (m + (j + 1)) := rfl
              rw [e, ← hu_def]
              linarith
          _ = 8 * ∑ j ∈ range n, ρ (j + 1) * u (j + 1) t ^ 2 := by rw [Finset.mul_sum]
          _ ≤ 8 * Q t := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [hQ_def, Finset.sum_range_succ']
              linarith [mul_nonneg (hρ0 0) (sq_nonneg (u 0 t))]
      linarith
    have hsplit : ∑ j ∈ range (n + 1), 11 * M * (ρ j * (prev (Z t) (m + j) + ric μ a t) ^ 2
            + ρ j * u j t ^ 2 + ρ j * (Z t (m + j + 1) + ric μ a t) ^ 2)
        = 11 * M * (∑ j ∈ range (n + 1), ρ j * (prev (Z t) (m + j) + ric μ a t) ^ 2
            + Q t + ∑ j ∈ range (n + 1), ρ j * (Z t (m + j + 1) + ric μ a t) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hQ_def]
    rw [hsplit] at step1
    have h11 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp (le_refl (Q t))) hqq)
      (by positivity : (0 : ℝ) ≤ 11 * M)
    nlinarith
  -- Gronwall for y = Q + K
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4400 / 187 * M ^ 2 := ⟨_, rfl⟩
  have hQ0 : Q 0 = 0 := by
    rw [hQ_def]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have : u j 0 = 0 := by
      rw [hu_def, hZ0 j hj]
      simp [ric]
    rw [this]; ring
  have hgr := le_mul_exp (y := fun t => Q t + K)
    (y' := fun t => ∑ j ∈ range (n + 1), ρ j * (2 * u j t * u' j t)) (T := ts) (c := 187 * M)
    (fun t ht => ((hQ t ht).continuousWithinAt.mono Icc_subset_Ici_self).add
      continuousWithinAt_const)
    (fun t ht => ((hQ t (Ico_subset_Icc_self ht)).add_const K).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => by
      have h1 := hQ' t (Ico_subset_Icc_self ht)
      have h2 : 187 * M * (Q t + K) = 187 * M * Q t + 4400 * M ^ 3 := by rw [hK]; ring
      show _ ≤ 187 * M * (Q t + K)
      rw [h2]; exact h1)
    ts ⟨hts0, le_rfl⟩
  have hgr' : Q ts + K ≤ K * Real.exp (187 * M * ts) := by
    have h := hgr
    simp only [hQ0, zero_add] at h
    exact h
  -- the middle of the run
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = (n + 1) / 2 := ⟨_, rfl⟩
  have hj0L : j0 ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
  have hmid : ρ j0 * u j0 ts ^ 2 ≤ Q ts := by
    rw [hQ_def]
    exact Finset.single_le_sum (f := fun j => ρ j * u j ts ^ 2)
      (fun j _ => mul_nonneg (hρ0 j) (sq_nonneg _)) hj0L
  have hu3 : 3 * M ≤ u j0 ts := by
    have := abs_le.mp (hZb ts ⟨hts0, le_rfl⟩ (m + j0))
    rw [hu_def, hwts]
    linarith
  have hu9 : 9 * M ^ 2 ≤ u j0 ts ^ 2 := by nlinarith
  have hKle : K ≤ 24 * M ^ 2 := by rw [hK]; nlinarith [sq_nonneg M]
  have hE := Real.exp_pos (187 * M * ts)
  have hchain : 9 * M ^ 2 * ρ j0 ≤ 24 * M ^ 2 * Real.exp (187 * M * ts) := by
    have h1 : ρ j0 * (9 * M ^ 2) ≤ ρ j0 * u j0 ts ^ 2 := mul_le_mul_of_nonneg_left hu9 (hρ0 j0)
    have h3 : K * Real.exp (187 * M * ts) ≤ 24 * M ^ 2 * Real.exp (187 * M * ts) :=
      mul_le_mul_of_nonneg_right hKle hE.le
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    linarith
  have hρj0 : ρ j0 < Real.exp (2 + 187 * M * ts) := by
    have hM2 : 0 < M ^ 2 := by positivity
    have h1 : 9 * ρ j0 ≤ 24 * Real.exp (187 * M * ts) := by
      have := hchain
      have e1 : 9 * M ^ 2 * ρ j0 = M ^ 2 * (9 * ρ j0) := by ring
      have e2 : 24 * M ^ 2 * Real.exp (187 * M * ts)
          = M ^ 2 * (24 * Real.exp (187 * M * ts)) := by ring
      rw [e1, e2] at this
      exact le_of_mul_le_mul_left this hM2
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2; linarith
    rw [Real.exp_add]
    calc ρ j0 ≤ 24 / 9 * Real.exp (187 * M * ts) := by linarith
      _ < 3 * Real.exp (187 * M * ts) := by linarith
      _ ≤ Real.exp 2 * Real.exp (187 * M * ts) := mul_le_mul_of_nonneg_right h2 hE.le
  have hd2 : 2 * (d j0 : ℝ) < 2 + 187 * M * ts := by
    rw [hρ_def] at hρj0
    exact Real.exp_lt_exp.mp hρj0
  have hdL : ((n + 1 : ℕ) : ℝ) ≤ 2 * (d j0 : ℝ) := by
    have : n + 1 ≤ 2 * d j0 := by rw [hd_def, hj0]; omega
    exact_mod_cast this
  have hts1 : 187 * M * ts < 187 * M * (1 / ((1 - μ) * a)) :=
    mul_lt_mul_of_pos_left htsR (by positivity)
  have hfin : ((n + 1 : ℕ) : ℝ) - 2 < 187 * M * (1 / ((1 - μ) * a)) := by linarith
  have hpa : 0 < (1 - μ) * a := by positivity
  calc (1 - μ) * a * (((n + 1 : ℕ) : ℝ) - 2)
      < (1 - μ) * a * (187 * M * (1 / ((1 - μ) * a))) := mul_lt_mul_of_pos_left hfin hpa
    _ = 187 * M := by field_simp

/-- **No a-priori bound in the critical space.** For every `M` there is a datum with
`‖Z0‖ ≤ 1` (a single run of `N²` coordinates equal to `-1/N`) whose solution exists for all
time and leaves the ball of radius `M`; this holds for every solution from that datum. -/
theorem unbounded_inflation {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (M : ℝ) :
    ∃ Z0 : L2, ‖Z0‖ ≤ 1 ∧
      (∃ Z : ℝ → L2, Z 0 = Z0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) ∧
      ∀ Z : ℝ → L2, Z 0 = Z0 → (∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) →
        ∃ t, 0 ≤ t ∧ M < ‖Z t‖ := by
  have hμ' : 0 < 1 - μ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (187 * M / (1 - μ) + 3) 3)
  have hN3 : (3 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNM : 187 * M / (1 - μ) + 3 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 1 / N := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; positivity
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = N ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : ℕ → ℝ, ∀ k, f k = if k < L then -a else 0 := ⟨_, fun _ => rfl⟩
  have hf0 : ∀ k ∉ range L, f k ^ 2 = 0 := by
    intro k hk; rw [Finset.mem_range] at hk; simp [hf_def, hk]
  have hfm : Memℓp f 2 := (memℓp_two_iff f).2 (summable_of_ne_finset_zero hf0)
  let Z0 : L2 := ⟨f, hfm⟩
  have hZ0k : ∀ k, Z0 k = f k := fun k => rfl
  have hnorm : ‖Z0‖ ≤ 1 := by
    have h1 : ‖Z0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_tsum]
      simp only [hZ0k]
      rw [tsum_eq_sum (s := range L) hf0]
      have hc : ∀ k ∈ range L, f k ^ 2 = a ^ 2 := by
        intro k hk; rw [Finset.mem_range] at hk; simp [hf_def, hk]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hL_def,
        ha_def]
      push_cast
      field_simp
    exact le_of_sq_le_sq' zero_le_one (by rw [h1]; norm_num)
  have hrun : NegRunBound Z0 L := finite_runBound (fun k hk => by
    rw [hZ0k, hf_def]; simp [show ¬ k < L by omega])
  refine ⟨Z0, hnorm, global_solution hμ0 hμ1.le Z0 hrun, ?_⟩
  intro Z hZ0 hZ
  by_contra hcon
  push_neg at hcon
  have hN1 : 0 < N := by exact_mod_cast hNpos
  have hL1 : 1 ≤ L := by rw [hL_def]; exact Nat.one_le_pow _ _ hN1
  have h := run_inflation (m := 0) hμ0 hμ1 ha hL1 hZ
    (fun j hj => by rw [hZ0, zero_add, hZ0k, hf_def]; simp [hj]) (fun t ht _ => hcon t ht)
  have hLc : ((L : ℕ) : ℝ) = (N : ℝ) ^ 2 := by rw [hL_def]; push_cast; ring
  rw [hLc, ha_def] at h
  have e : 1 / (N : ℝ) * ((N : ℝ) ^ 2 - 2) = N - 2 / N := by field_simp
  have h2N : 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; linarith
  have h3 : (1 - μ) * (N - 3) ≤ (1 - μ) * (1 / N * ((N : ℝ) ^ 2 - 2)) := by
    rw [e]; apply mul_le_mul_of_nonneg_left _ hμ'.le; linarith
  have h187 : 187 * M < (N - 3) * (1 - μ) :=
    (div_lt_iff₀ hμ').mp (by linarith)
  rw [mul_assoc] at h
  linarith

end Obukhov
