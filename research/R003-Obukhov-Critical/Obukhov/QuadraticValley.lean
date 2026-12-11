import Obukhov.Valley

/-!
# Quadratic valleys
On a short interval, the supremum over a whole tail and over time is at most
twice its initial supremum. A valley whose right neighbor is comparable to that
initial tail and whose own magnitude is small at the quadratic scale activates.
-/

open Set
noncomputable section
namespace Obukhov

private lemma quad_displacement {μ d D : ℝ} {Z : ℝ → L2}
    (hd : 0 ≤ d) (hZ : ∀ t ∈ Icc 0 d, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 d) t)
    (n : ℕ) (hD : ∀ t ∈ Icc 0 d, |F μ (Z t) n| ≤ D)
    (t : ℝ) (ht : t ∈ Icc 0 d) : |Z t n - Z 0 n| ≤ D * t := by
  have h := (convex_Icc (0 : ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => hasDerivWithinAt_coord (hZ u hu) n)
    (fun u hu => by simpa only [Real.norm_eq_abs] using hD u hu)
    (left_mem_Icc.2 hd) ht
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using h

private lemma quad_abs_prev_le {z : L2} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ n, |z n| ≤ M) (n : ℕ) : |prev z n| ≤ M := by
  cases n with
  | zero => simpa using hM
  | succ n => simpa using hz n

private lemma quad_F_le {μ A B : ℝ} {z : L2} {n : ℕ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hA : 0 ≤ A)
    (hp : |prev z n| ≤ A) (hn : |z n| ≤ B)
    (hs1 : |z (n + 1)| ≤ A) (hs2 : |z (n + 1)| ≤ B) :
    |F μ z n| ≤ 2 * A * B := by
  have hsq : (z (n + 1)) ^ 2 ≤ A * B := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul hs1 hs2 (abs_nonneg _) hA
  have hprod : |prev z n * z n| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul hp hn (abs_nonneg _) hA
  rw [F_apply]
  calc
    _ ≤ |μ * z (n + 1) ^ 2| + |prev z n * z n| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (μ * z (n + 1) ^ 2) (-(prev z n * z n))
    _ ≤ A * B + A * B := by
      apply add_le_add _ hprod
      rw [abs_of_nonneg (mul_nonneg hμ (sq_nonneg _))]
      exact (mul_le_of_le_one_left (sq_nonneg _) hμ1).trans hsq
    _ = _ := by ring

private def quadValues (Z : ℝ → L2) (k : ℕ) (d : ℝ) : Set ℝ :=
  {q | ∃ t ∈ Icc 0 d, ∃ n ≥ k, q = |Z t n|}

/-- An elementary short-time tail bound, using the supremum over a space-time rectangle. -/
theorem quadratic_tail_bound {μ d A M : ℝ} {Z : ℝ → L2}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hdM : 4 * M * d ≤ 1)
    (hZ : ∀ t ∈ Icc 0 d, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 d) t)
    (habs : ∀ t ∈ Icc 0 d, ∀ n, |Z t n| ≤ M) (k : ℕ)
    (hA : ∀ n ≥ k, |Z 0 n| ≤ A) :
    ∀ t ∈ Icc 0 d, ∀ n ≥ k, |Z t n| ≤ 2 * A := by
  let V := quadValues Z k d
  let S := sSup V
  have hne : V.Nonempty := ⟨|Z 0 k|, 0, left_mem_Icc.2 hd, k, le_rfl, rfl⟩
  have hb : BddAbove V := ⟨M, by
    rintro _ ⟨t, ht, n, _, rfl⟩
    exact habs t ht n⟩
  have hS (t : ℝ) (ht : t ∈ Icc 0 d) (n : ℕ) (hn : k ≤ n) :
      |Z t n| ≤ S := le_csSup hb ⟨t, ht, n, hn, rfl⟩
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 (left_mem_Icc.2 hd) k le_rfl)
  have hDb (n : ℕ) (hn : k ≤ n) (t : ℝ) (ht : t ∈ Icc 0 d) :
      |F μ (Z t) n| ≤ 2 * M * S :=
    quad_F_le hμ hμ1 hM (quad_abs_prev_le hM (habs t ht) n)
      (hS t ht n hn) (habs t ht (n + 1)) (hS t ht (n + 1) (by omega))
  have himprove : S ≤ A + (2 * M * S) * d := by
    apply csSup_le hne
    rintro _ ⟨t, ht, n, hn, rfl⟩
    calc
      |Z t n| = |(Z t n - Z 0 n) + Z 0 n| := by rw [sub_add_cancel]
      _ ≤ |Z t n - Z 0 n| + |Z 0 n| := abs_add_le _ _
      _ ≤ (2 * M * S) * t + A := add_le_add
        (quad_displacement hd hZ n (hDb n hn) t ht) (hA n hn)
      _ ≤ A + (2 * M * S) * d := by
        have h := mul_le_mul_of_nonneg_left ht.2
          (show 0 ≤ 2 * M * S by positivity)
        linarith
  have hhalf := mul_le_mul_of_nonneg_right hdM hS0
  have hnext : S ≤ 2 * A := by nlinarith only [himprove, hhalf]
  exact fun t ht n hn => (hS t ht n hn).trans hnext

/-- A uniform quadratic activation threshold when the right neighbor controls the tail. -/
theorem quadratic_valley_flip {μ d M C a : ℝ} {Z : ℝ → L2}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hd : 0 < d) (hM : 0 < M) (hC : 0 < C)
    (hdM : 4 * M * d ≤ 1) (hdC : 16 * C ^ 2 * M * d ≤ 1)
    (hZ : ∀ t ∈ Icc 0 d, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 d) t)
    (habs : ∀ t ∈ Icc 0 d, ∀ n, |Z t n| ≤ M) (k : ℕ)
    (ha : 0 < a) (hinit : -(Z 0 (k + 1)) = a)
    (htail : ∀ n ≥ k, |Z 0 n| ≤ C * a)
    (hsmall : -(Z 0 k) ≤ μ * d / 8 * a ^ 2) : 0 ≤ Z d k := by
  have hal : a ≤ M := by
    rw [← hinit]
    exact (neg_le_abs _).trans (habs 0 (left_mem_Icc.2 hd.le) (k + 1))
  have hbound := quadratic_tail_bound hμ.le hμ1 hM.le hd.le hdM hZ habs k htail
  have hDer (t : ℝ) (ht : t ∈ Icc 0 d) : |F μ (Z t) (k + 1)| ≤ 8 * C ^ 2 * a ^ 2 := by
    rw [show 8 * C ^ 2 * a ^ 2 = 2 * (2 * (C * a)) * (2 * (C * a)) by ring]
    exact quad_F_le hμ.le hμ1 (by positivity)
      (by simpa using hbound t ht k le_rfl)
      (hbound t ht (k + 1) (by omega))
      (hbound t ht (k + 2) (by omega))
      (hbound t ht (k + 2) (by omega))
  have hright (t : ℝ) (ht : t ∈ Icc 0 d) : a / 2 ≤ -(Z t (k + 1)) := by
    have h := quad_displacement hd.le hZ (k + 1) hDer t ht
    have ht' := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 8 * C ^ 2 * a ^ 2 by positivity)
    have ha' := mul_le_mul_of_nonneg_left hal (show 0 ≤ 16 * C ^ 2 * d by positivity)
    have hh : 16 * C ^ 2 * a * d ≤ 1 := by nlinarith only [ha', hdC]
    have hh' := mul_le_mul_of_nonneg_right hh ha.le
    have hUpper := (le_abs_self (Z t (k + 1) - Z 0 (k + 1))).trans h
    nlinarith only [hinit, ht', hh', hUpper]
  let c : ℝ := μ * a ^ 2 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hMd : M * d ≤ 1 / 2 := by linarith
  have hZc : ContinuousOn Z (Icc 0 d) := fun t ht => (hZ t ht).continuousWithinAt
  by_contra! hdneg
  have hend := valley_affine (x := fun t => -(Z t k)) (x' := fun t => -(F μ (Z t) k))
    hM hc hd hMd (((coord k).continuous.comp_continuousOn hZc).neg)
    (valley_right_deriv hZ le_rfl k)
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have hn : 0 ≤ -(Z t k) := by
        by_contra! h
        have hstop := valley_sign hμ.le htc.2 (fun s hs =>
          (hZ s ⟨ht.1.trans hs.1, hs.2⟩).mono (Icc_subset_Icc_left ht.1)) k (by linarith)
        exact (not_le_of_gt hdneg) hstop
      have hprev := (neg_le_abs _).trans (quad_abs_prev_le hM.le (habs t htc) k)
      have hp := mul_le_mul_of_nonneg_right hprev hn
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ a / 2) (hright t htc) 2
      have hh := mul_le_mul_of_nonneg_left hsq hμ.le
      simp only [F_apply]
      dsimp [c]
      nlinarith)
    (by dsimp [c]; convert hsmall using 1; ring)
  linarith

/-- Uniform right-neighbor dominance and arbitrarily deep quadratic valleys. -/
def HasQuadraticValleys (z : L2) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, 0 < -(z (k + 1)) ∧
    (∀ n ≥ k, |z n| ≤ C * (-(z (k + 1)))) ∧ -(z k) ≤ ε * (-(z (k + 1))) ^ 2

/-- Quadratic valleys create arbitrarily high barriers at every positive time
for which a solution is defined. -/
theorem quadratic_valleys_create_barriers {μ T : ℝ} {Z : ℝ → L2}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hval : HasQuadraticValleys (Z 0)) :
    ∀ N : ℕ, ∃ k ≥ N, 0 ≤ Z T k := by
  obtain ⟨C, hC, hval⟩ := hval
  have hc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  obtain ⟨m, hm⟩ := isCompact_Icc.bddAbove_image hc.norm
  let M := max m 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb : ∀ t ∈ Icc 0 T, ∀ n, |Z t n| ≤ M := fun t ht n =>
    (abs_apply_le _ _).trans ((hm (mem_image_of_mem (fun s => ‖Z s‖) ht)).trans (le_max_left _ _))
  let d := min T (min (1 / (4 * M)) (1 / (16 * C ^ 2 * M)))
  have hd : 0 < d := lt_min hT (lt_min (by positivity) (by positivity))
  have hdT : d ≤ T := min_le_left _ _
  have hd1 : d ≤ 1 / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : d ≤ 1 / (16 * C ^ 2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hdM : 4 * M * d ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hd1
  have hdC : 16 * C ^ 2 * M * d ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 16 * C ^ 2 * M)).mp hd2
  intro N
  obtain ⟨k, hk, hk1, hktail, hksmall⟩ := hval (μ * d / 8) (by positivity) N
  have hfl := quadratic_valley_flip hμ hμ1 hd hM hC hdM hdC
    (fun t ht => (hZ t (Icc_subset_Icc_right hdT ht)).mono (Icc_subset_Icc_right hdT))
    (fun t ht => hb t (Icc_subset_Icc_right hdT ht)) k hk1 rfl hktail hksmall
  have hs := valley_sign hμ.le hdT
    (fun t ht => (hZ t (Icc_subset_Icc_left hd.le ht)).mono (Icc_subset_Icc_left hd.le))
    k hfl
  exact ⟨k, hk, hs⟩

/-- Deep quadratic valleys suffice for a unique global solution. -/
theorem quadratic_valleys_global {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (Z0 : L2)
    (hval : HasQuadraticValleys Z0) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧ (∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) ∧
      ∀ W : ℝ → L2, W 0 = Z0 →
        (∀ t, 0 ≤ t → HasDerivWithinAt W (F μ (W t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → W t = Z t := by
  obtain ⟨d, hd, U, hU0, hU⟩ := valley_local_solution hμ.le hμ1 Z0
  obtain ⟨V, hV0, hV⟩ := barrier_global hμ hμ1 (U d)
    (quadratic_valleys_create_barriers hμ hμ1 hd hU (by simpa only [hU0] using hval))
  obtain ⟨Z, hZ0, hZ⟩ := valley_join_solutions hd hU hV hV0
  have h0 := hZ0.trans hU0
  exact ⟨Z, h0, hZ, fun W hW0 hW => global_unique hμ.le hμ1 hW hZ (hW0.trans h0.symm)⟩

private def quadMagnitude (n : ℕ) : ℝ :=
  let q : ℝ := 1 / ((n / 2 : ℕ) + 1 : ℝ)
  if n % 2 = 0 then q ^ 3 else q

private lemma quadMagnitude_pos (n : ℕ) : 0 < quadMagnitude n := by
  unfold quadMagnitude
  split <;> positivity

private lemma quadMagnitude_le_recip (n : ℕ) :
    quadMagnitude n ≤ 1 / ((n / 2 : ℕ) + 1 : ℝ) := by
  let q : ℝ := 1 / ((n / 2 : ℕ) + 1 : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hq2 : q ^ 2 ≤ q := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hq1 hq.le
  have hq3 : q ^ 3 ≤ q := by
    rw [show q ^ 3 = q * q ^ 2 by ring]
    exact (mul_le_mul hq1 hq2 (sq_nonneg q) zero_le_one).trans_eq (one_mul _)
  unfold quadMagnitude
  split
  · exact hq3
  · exact le_rfl

private lemma quadMagnitude_le (n : ℕ) : quadMagnitude n ≤ 2 / ((n : ℝ) + 1) := by
  have hnat : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  have hcast : (n : ℝ) + 1 ≤ 2 * ((n / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast hnat
  exact (quadMagnitude_le_recip n).trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hcast))

/-- An everywhere-negative critical datum: even magnitudes `(j+1)⁻³`,
odd magnitudes `(j+1)⁻¹`. -/
def strictNegativeQuadraticDatum : L2 := ⟨fun n => -quadMagnitude n, by
  change Memℓp (fun n : ℕ => -quadMagnitude n) 2
  rw [memℓp_two_iff]
  have hS := (summable_nat_add_iff 1).2
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  have hS' : Summable (fun n : ℕ => (2 / ((n : ℝ) + 1)) ^ 2) := by
    refine (hS.mul_left 4).congr (fun n => ?_)
    norm_num [Nat.cast_add, div_pow, div_eq_mul_inv, mul_pow, inv_pow]
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hS'
  rw [neg_sq]
  exact pow_le_pow_left₀ (quadMagnitude_pos n).le (quadMagnitude_le n) 2⟩

/-- The quadratic example is strictly negative at every index. -/
theorem strictNegativeQuadraticDatum_neg (n : ℕ) : strictNegativeQuadraticDatum n < 0 :=
  neg_neg_of_pos (quadMagnitude_pos n)

/-- The given alternating data satisfy the quadratic valley hypothesis with comparison factor 1. -/
theorem strictNegativeQuadraticDatum_quadratic : HasQuadraticValleys strictNegativeQuadraticDatum := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε N
  obtain ⟨j, hj⟩ := exists_nat_gt (max (N : ℝ) (1 / ε))
  have hNj : N ≤ j := Nat.le_of_lt (Nat.cast_lt.mp ((le_max_left _ _).trans_lt hj))
  have hden : (1 / ε : ℝ) < (j : ℝ) + 1 := by
    have := (le_max_right _ _).trans_lt hj
    linarith
  let q : ℝ := 1 / ((j : ℝ) + 1)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq : q ≤ ε := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity)]
    have h := (div_lt_iff₀ hε).mp hden
    nlinarith
  have heven : quadMagnitude (2 * j) = q ^ 3 := by
    simp [quadMagnitude, q, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega]
  have hodd : quadMagnitude (2 * j + 1) = q := by
    simp [quadMagnitude, q, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 1) / 2 = j by omega]
  refine ⟨2 * j, by omega, ?_, ?_, ?_⟩
  · change 0 < -(-quadMagnitude (2 * j + 1))
    simpa only [neg_neg, hodd] using hq0
  · intro n hn
    change |-quadMagnitude n| ≤ 1 * (-(-quadMagnitude (2 * j + 1)))
    rw [abs_neg, abs_of_nonneg (quadMagnitude_pos n).le, neg_neg, hodd, one_mul]
    refine (quadMagnitude_le_recip n).trans ?_
    dsimp [q]
    have hn' : j ≤ n / 2 := by omega
    have hnR : (j : ℝ) + 1 ≤ ((n / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hn'
    exact one_div_le_one_div_of_le (by positivity) hnR
  · change -(-quadMagnitude (2 * j)) ≤ ε * (-(-quadMagnitude (2 * j + 1))) ^ 2
    simp only [neg_neg, heven, hodd]
    calc
      q ^ 3 = q * q ^ 2 := by ring
      _ ≤ ε * q ^ 2 := mul_le_mul_of_nonneg_right hq (by positivity)


/-- The specific quadratic example does not satisfy the earlier cubic criterion. -/
theorem strictNegativeQuadraticDatum_not_cubic : ¬ HasCubicValleys strictNegativeQuadraticDatum := by
  intro h
  obtain ⟨k, _, _, hk⟩ := h (1 / 2) (by norm_num) 0
  change -(-quadMagnitude k) ≤ (1 / 2) * (-(-quadMagnitude (k + 1))) ^ 3 at hk
  simp only [neg_neg] at hk
  have hpos : 0 < (quadMagnitude (k + 1)) ^ 3 := pow_pos (quadMagnitude_pos _) _
  have hge : (quadMagnitude (k + 1)) ^ 3 ≤ quadMagnitude k := by
    by_cases hEven : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp [quadMagnitude, hEven, hodd, hdiv]
    · have hqk : quadMagnitude k = 1 / ((k / 2 : ℕ) + 1 : ℝ) := by
        simp [quadMagnitude, hEven]
      have hin : (k / 2 : ℕ) ≤ (k + 1) / 2 := by omega
      have hin' : ((k / 2 : ℕ) + 1 : ℝ) ≤ (((k + 1) / 2 : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hin
      have hmono : quadMagnitude (k + 1) ≤ quadMagnitude k := by
        rw [hqk]
        exact (quadMagnitude_le_recip _).trans (one_div_le_one_div_of_le (by positivity) hin')
      have h1 : quadMagnitude (k + 1) ≤ 1 := by
        apply (quadMagnitude_le_recip _).trans
        exact (div_le_iff₀ (by positivity)).mpr (by simp)
      have h2 := mul_le_mul_of_nonneg_left h1 (quadMagnitude_pos (k + 1)).le
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (quadMagnitude (k + 1)))
      nlinarith only [hmono, h2, h3]
  linarith

end Obukhov
