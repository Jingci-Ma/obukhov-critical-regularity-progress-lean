import Obukhov.QuadraticValley

/-!
# A scale-invariant threshold at the quadratic exponent

It suffices that the quadratic ratio be uniformly small on a cofinal sequence;
it does not have to tend to zero. The threshold is in terms of the initial
critical norm, not an unknown norm of a solution on its future time interval.
-/

open Set
noncomputable section
namespace Obukhov

private lemma threshold_short_sol {μ C : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hC : 1 ≤ C) (z0 : L2) (hB : 0 < ‖z0‖) :
    let d := 1 / (32 * C ^ 2 * ‖z0‖)
    ∃ Z : ℝ → L2, Z 0 = z0 ∧
      (∀ t ∈ Icc 0 d, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 d) t) ∧
      (∀ t ∈ Icc 0 d, ‖Z t‖ ≤ 2 * ‖z0‖) := by
  let B := ‖z0‖
  let R := 2 * B
  let d := 1 / (32 * C ^ 2 * B)
  change ∃ Z : ℝ → L2, Z 0 = z0 ∧
    (∀ t ∈ Icc 0 d, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 d) t) ∧
    (∀ t ∈ Icc 0 d, ‖Z t‖ ≤ R)
  have hR : 0 < R := by dsimp [R, B]; positivity
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 < d := by dsimp [d, B]; positivity
  obtain ⟨Z, h0, hZ⟩ := exists_cut_sol hμ hμ1 hR z0 hd.le
  have hrd : 4 * R ^ 2 * d ≤ B := by
    dsimp [d, R]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hC2 : 1 ≤ C ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hC2 (sq_nonneg B)
    nlinarith only [hh, sq_nonneg B]
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 d) : ‖Z t‖ ≤ R := by
    have hdif := (convex_Icc (0 : ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le
      hZ (fun u _ => norm_G_le hμ hμ1 hR (Z u)) (left_mem_Icc.2 hd.le) ht
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hdif
    have hdiff := hdif.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hrd)
    calc
      ‖Z t‖ = ‖(Z t - Z 0) + Z 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖Z t - Z 0‖ + ‖Z 0‖ := norm_add_le _ _
      _ ≤ R := by
        rw [h0] at hdiff ⊢
        change ‖Z t - z0‖ + B ≤ 2 * B
        linarith
  refine ⟨Z, h0, ?_, hnorm⟩
  intro t ht
  simpa [G, cut_eq_self hR (hnorm t ht)] using hZ t ht

/-- A scale-invariant small quadratic ratio on a cofinal set of valleys. -/
def HasThresholdQuadraticValleys (μ : ℝ) (z0 : L2) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ k ≥ N, 0 < -(z0 (k + 1)) ∧
    (∀ n ≥ k, |z0 n| ≤ C * (-(z0 (k + 1)))) ∧
    -(z0 k) ≤ μ / (256 * C ^ 2 * ‖z0‖) * (-(z0 (k + 1))) ^ 2

/-- A uniform smallness threshold suffices for the common-time switch and a
unique global critical-space solution. -/
theorem threshold_quadratic_valleys_global {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (z0 : L2)
    (hval : HasThresholdQuadraticValleys μ z0) :
    ∃ Z : ℝ → L2, Z 0 = z0 ∧ (∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) ∧
      ∀ W : ℝ → L2, W 0 = z0 →
        (∀ t, 0 ≤ t → HasDerivWithinAt W (F μ (W t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → W t = Z t := by
  obtain ⟨C, hC, hval⟩ := hval
  obtain ⟨k₀, _, ha₀, _, _⟩ := hval 0
  have hB : 0 < ‖z0‖ := ha₀.trans_le ((neg_le_abs _).trans (abs_apply_le _ _))
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let M := 2 * ‖z0‖
  let d := 1 / (32 * C ^ 2 * ‖z0‖)
  have hM : 0 < M := by dsimp [M]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨U, hU0, hU, hUnorm⟩ := threshold_short_sol hμ.le hμ1 hC z0 hB
  have hdM : 4 * M * d ≤ 1 := by
    dsimp [M, d]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hc2 : 1 ≤ C ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hc2 hB.le
    nlinarith only [hh, hB.le]
  have hdC : 16 * C ^ 2 * M * d ≤ 1 := by
    dsimp [M, d]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    ring_nf
    exact le_rfl
  have hsmallc : μ / (256 * C ^ 2 * ‖z0‖) = μ * d / 8 := by
    dsimp [d]
    ring
  have hbar (N : ℕ) : ∃ k ≥ N, 0 ≤ U d k := by
    obtain ⟨k, hk, ha₁, hkt, hks⟩ := hval N
    refine ⟨k, hk, quadratic_valley_flip hμ hμ1 hd hM hC0 hdM hdC hU
      (fun t ht n => (abs_apply_le _ _).trans (hUnorm t ht)) k ha₁ ?_ ?_ ?_⟩
    · simp [hU0]
    · simpa only [hU0] using hkt
    · simpa only [hU0, ← hsmallc] using hks
  obtain ⟨V, hV0, hV⟩ := barrier_global hμ hμ1 (U d) hbar
  obtain ⟨Z, hZ0, hZ⟩ := valley_join_solutions hd hU hV hV0
  have h0 := hZ0.trans hU0
  exact ⟨Z, h0, hZ, fun W hW0 hW => global_unique hμ.le hμ1 hW hZ (hW0.trans h0.symm)⟩


private def thresholdMagnitude (ε : ℝ) (n : ℕ) : ℝ :=
  let q : ℝ := 1 / ((n / 2 : ℕ) + 1 : ℝ)
  if n % 2 = 0 then ε * q ^ 2 else q

private lemma thresholdMagnitude_nonneg {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ thresholdMagnitude ε n := by
  unfold thresholdMagnitude
  split <;> positivity

private lemma thresholdMagnitude_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    0 < thresholdMagnitude ε n := by
  unfold thresholdMagnitude
  split <;> positivity

private lemma thresholdMagnitude_le_recip {ε : ℝ} (hε : ε ≤ 1) (n : ℕ) :
    thresholdMagnitude ε n ≤ 1 / ((n / 2 : ℕ) + 1 : ℝ) := by
  let q : ℝ := 1 / ((n / 2 : ℕ) + 1 : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hq2 : q ^ 2 ≤ q := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hq1 hq.le
  unfold thresholdMagnitude
  split
  · exact (mul_le_of_le_one_left (sq_nonneg q) hε).trans hq2
  · exact le_rfl

private lemma thresholdMagnitude_le {ε : ℝ} (hε : ε ≤ 1) (n : ℕ) :
    thresholdMagnitude ε n ≤ 2 / ((n : ℝ) + 1) := by
  have hnat : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  have hcast : (n : ℝ) + 1 ≤ 2 * ((n / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast hnat
  exact (thresholdMagnitude_le_recip hε n).trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hcast))

/-- The strict-negative datum whose even magnitudes are `ε/(j+1)²`
and odd magnitudes `1/(j+1)`. -/
def thresholdQuadraticDatum (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : L2 :=
  ⟨fun n => -thresholdMagnitude ε n, by
    change Memℓp (fun n : ℕ => -thresholdMagnitude ε n) 2
    rw [memℓp_two_iff]
    have hS := (summable_nat_add_iff 1).2
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
    have hS' : Summable (fun n : ℕ => (2 / ((n : ℝ) + 1)) ^ 2) := by
      refine (hS.mul_left 4).congr (fun n => ?_)
      norm_num [Nat.cast_add, div_pow, div_eq_mul_inv, mul_pow, inv_pow]
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hS'
    rw [neg_sq]
    exact pow_le_pow_left₀ (thresholdMagnitude_nonneg hε0 n) (thresholdMagnitude_le hε1 n) 2⟩

/-- The datum is strictly negative at every index when the coefficient is positive. -/
theorem thresholdQuadraticDatum_neg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    thresholdQuadraticDatum ε hε0.le hε1 n < 0 :=
  neg_neg_of_pos (thresholdMagnitude_pos hε0 n)

private lemma thresholdDatum_norm_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖thresholdQuadraticDatum ε hε0 hε1‖ ≤ ‖thresholdQuadraticDatum 1 zero_le_one le_rfl‖ := by
  apply le_of_sq_le_sq' (norm_nonneg _)
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
  apply Summable.tsum_le_tsum _ (summable_sq _) (summable_sq _)
  intro n
  change (-thresholdMagnitude ε n) ^ 2 ≤ (-thresholdMagnitude 1 n) ^ 2
  simp only [neg_sq]
  apply pow_le_pow_left₀ (thresholdMagnitude_nonneg hε0 n) _ 2
  unfold thresholdMagnitude
  split
  · exact mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)
  · exact le_rfl

/-- The reciprocal profile gives a concrete datum meeting the fixed threshold
for every positive parameter μ. -/
theorem exists_thresholdQuadraticDatum {μ : ℝ} (hμ : 0 < μ) :
    ∃ ε : ℝ, ∃ hε0 : 0 < ε, ∃ hε1 : ε ≤ 1,
      HasThresholdQuadraticValleys μ (thresholdQuadraticDatum ε hε0.le hε1) := by
  let B := ‖thresholdQuadraticDatum 1 zero_le_one le_rfl‖
  have hB : 0 < B := by
    have hn := thresholdQuadraticDatum_neg (ε := 1) (by norm_num) (by norm_num) 1
    exact (abs_pos.mpr (ne_of_lt hn)).trans_le (abs_apply_le _ _)
  let ε := min 1 (μ / (256 * B))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  let u := thresholdQuadraticDatum ε hε0.le hε1
  have hu : 0 < ‖u‖ :=
    (abs_pos.mpr (ne_of_lt (thresholdQuadraticDatum_neg hε0 hε1 1))).trans_le (abs_apply_le _ _)
  have hεμ : ε ≤ μ / (256 * ‖u‖) := by
    refine (min_le_right _ _).trans (div_le_div_of_nonneg_left hμ.le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left (thresholdDatum_norm_le hε0.le hε1) (by norm_num)
  refine ⟨ε, hε0, hε1, 1, le_rfl, fun N => ?_⟩
  let j := N
  let q : ℝ := 1 / ((j : ℝ) + 1)
  have heven : thresholdMagnitude ε (2 * j) = ε * q ^ 2 := by
    simp [thresholdMagnitude, q, show (2 * j) % 2 = 0 by omega,
      show (2 * j) / 2 = j by omega]
  have hodd : thresholdMagnitude ε (2 * j + 1) = q := by
    simp [thresholdMagnitude, q, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 1) / 2 = j by omega]
  refine ⟨2 * j, by dsimp [j]; omega, ?_, ?_, ?_⟩
  · change 0 < -(-thresholdMagnitude ε (2 * j + 1))
    rw [neg_neg, hodd]
    dsimp [q]
    positivity
  · intro n hn
    change |-thresholdMagnitude ε n| ≤ 1 * -(-thresholdMagnitude ε (2 * j + 1))
    rw [abs_neg, abs_of_nonneg (thresholdMagnitude_nonneg hε0.le n), neg_neg, hodd, one_mul]
    refine (thresholdMagnitude_le_recip hε1 n).trans ?_
    dsimp [q]
    have hJ : j ≤ n / 2 := by omega
    have hJR : (j : ℝ) + 1 ≤ ((n / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hJ
    exact one_div_le_one_div_of_le (by positivity) hJR
  · change -(-thresholdMagnitude ε (2 * j)) ≤ μ / (256 * (1 : ℝ) ^ 2 * ‖u‖) *
      (-(-thresholdMagnitude ε (2 * j + 1))) ^ 2
    simp only [neg_neg, heven, hodd, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_right hεμ (sq_nonneg _)

/-- The fixed-threshold example does not satisfy the vanishing-ratio quadratic criterion. -/
theorem thresholdQuadraticDatum_not_vanishing {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ HasQuadraticValleys (thresholdQuadraticDatum ε hε0.le hε1) := by
  intro h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨k, _, _, _, hk⟩ := h (ε / 2) (by positivity) 0
  change -(-thresholdMagnitude ε k) ≤ ε / 2 *
    (-(-thresholdMagnitude ε (k + 1))) ^ 2 at hk
  simp only [neg_neg] at hk
  have hpos : 0 < thresholdMagnitude ε (k + 1) := thresholdMagnitude_pos hε0 _
  have hge : ε * (thresholdMagnitude ε (k + 1)) ^ 2 ≤ thresholdMagnitude ε k := by
    by_cases he : k % 2 = 0
    · have ho : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp [thresholdMagnitude, he, ho, hdiv]
    · have hqk : thresholdMagnitude ε k = 1 / ((k / 2 : ℕ) + 1 : ℝ) := by
        simp [thresholdMagnitude, he]
      have hib : (k / 2 : ℕ) ≤ (k + 1) / 2 := by omega
      have hi' : ((k / 2 : ℕ) + 1 : ℝ) ≤ (((k + 1) / 2 : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hib
      have hm : thresholdMagnitude ε (k + 1) ≤ thresholdMagnitude ε k := by
        rw [hqk]
        exact (thresholdMagnitude_le_recip hε1 _).trans (one_div_le_one_div_of_le (by positivity) hi')
      have h1 : thresholdMagnitude ε (k + 1) ≤ 1 := by
        apply (thresholdMagnitude_le_recip hε1 _).trans
        exact (div_le_iff₀ (by positivity)).mpr (by simp)
      have hsq : (thresholdMagnitude ε (k + 1)) ^ 2 ≤ thresholdMagnitude ε (k + 1) := by
        simpa [pow_two] using mul_le_mul_of_nonneg_left h1 hpos.le
      exact (mul_le_of_le_one_left (sq_nonneg _) hε1).trans (hsq.trans hm)
  have hh := mul_pos hε0 (sq_pos_of_pos hpos)
  nlinarith only [hk, hge, hh]

end Obukhov
