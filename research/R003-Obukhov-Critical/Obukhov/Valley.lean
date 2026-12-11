import Obukhov.Exposure
import Obukhov.Barrier
import Mathlib.Analysis.PSeries

/-!
# Valleys in a strictly negative tail

Arbitrarily far out, suppose the magnitude of a negative coordinate is arbitrarily
small compared with the cube of the magnitude of its negative right neighbor.
Each such valley crosses zero during any given short interval of existence (for
a sufficiently strong valley), and nonnegative coordinates cannot switch back.
-/

open Set

noncomputable section

namespace Obukhov

/-- A scalar comparison with a constant negative forcing. -/
lemma valley_affine {x x' : ℝ → ℝ} {M c d : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hd : 0 < d) (hMd : M * d ≤ 1 / 2)
    (hx : ContinuousOn x (Icc 0 d))
    (hx' : ∀ t ∈ Ico 0 d, HasDerivWithinAt x (x' t) (Ici t) t)
    (hder : ∀ t ∈ Ico 0 d, x' t ≤ M * x t - c)
    (h0 : x 0 ≤ c * d / 2) : x d < 0 := by
  have hconst : M * (c / M) = c := by field_simp [ne_of_gt hM]
  have hx0M : x 0 - c / M ≤ 0 := by
    have h1 : M * x 0 ≤ M * (c * d / 2) :=
      mul_le_mul_of_nonneg_left h0 hM.le
    have h2 : c * (M * d) ≤ c * (1 / 2) :=
      mul_le_mul_of_nonneg_left hMd hc.le
    have h3 : M * (x 0 - c / M) ≤ 0 := by
      rw [mul_sub, hconst]
      nlinarith
    exact nonpos_of_mul_nonpos_right h3 hM
  have hexp := le_mul_exp (y := fun t => x t - c / M) (y' := x') (c := M)
    (hx.sub continuousOn_const) (fun t ht => (hx' t ht).sub_const _)
    (fun t ht => by rw [mul_sub, hconst]; exact hder t ht) d (right_mem_Icc.2 hd.le)
  have hlin := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (M * d)) hx0M
  have hprod : (x 0 - c / M) * (M * d + 1) = x 0 * (M * d + 1) - c * d - c / M := by
    calc
      _ = x 0 * (M * d + 1) - (M * (c / M)) * d - c / M := by ring
      _ = _ := by rw [hconst]
  rw [hprod] at hlin
  have hbound : x 0 * (M * d + 1) ≤ (c * d / 2) * (M * d + 1) :=
    mul_le_mul_of_nonneg_right h0 (by positivity)
  have hbound' : c * d / 2 * (M * d + 1) ≤ c * d / 2 * (3 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcp : 0 < c * d := mul_pos hc hd
  linarith

private lemma valley_norm_bound {μ M : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {z : L2} (hz : ‖z‖ ≤ M) (k : ℕ) : |F μ z k| ≤ 4 * M ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  have h := norm_F_le μ z
  rw [abs_of_nonneg hμ] at h
  have hq := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h1 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * μ + 2)
  have h2 := mul_le_mul_of_nonneg_right (show 2 * μ + 2 ≤ 4 by linarith) (sq_nonneg M)
  exact (abs_apply_le (F μ z) k).trans (h.trans (h1.trans h2))

lemma valley_right_deriv {μ T d : ℝ} {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hdT : d ≤ T) (k : ℕ) :
    ∀ t ∈ Ico 0 d, HasDerivWithinAt (fun s => -(Z s k)) (-(F μ (Z t) k)) (Ici t) t := by
  intro t ht
  have hmem : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le hdT⟩
  exact ((hasDerivWithinAt_coord (hZ t (Ico_subset_Icc_self hmem)) k).neg).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hmem)

lemma valley_sign {μ a b : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (ha : 0 ≤ Z a k) : 0 ≤ Z b k := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hc : Continuous (clampPath hab Z) := continuous_clampPath hab hZc
  have h := le_mul_exp_integral_Icc (y := fun t => -(Z t k))
    (y' := fun t => -(F μ (Z t) k)) (b := fun t => -prev (clampPath hab Z t) k)
    (a := a) (T := b) (continuous_prev_comp hc k).neg
    (((coord k).continuous.comp_continuousOn hZc).neg)
    (fun t ht => ((hasDerivWithinAt_coord (hZ t (Ico_subset_Icc_self ht)) k).neg).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      simp only [F_apply, clampPath_of_mem hab Z (Ico_subset_Icc_self ht)]
      nlinarith [mul_nonneg hμ (sq_nonneg (Z t (k + 1)))])
    b (right_mem_Icc.2 hab)
  have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
    (Real.exp_pos (∫ t in a..b, -prev (clampPath hab Z t) k)).le
  linarith

/-- Explicit local activation threshold, with `a` the magnitude of the right neighbor. -/
theorem valley_flip {μ T M s a : ℝ} {Z : ℝ → L2}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hM : 0 < M) (hs : 0 < s)
    (hsT : s * M ≤ T) (hsM : 8 * M ^ 2 * s ≤ 1)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hZb : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ M) (k : ℕ)
    (ha : 0 < a) (hinit : -(Z 0 (k + 1)) = a)
    (hsmall : -(Z 0 k) ≤ μ * s / 8 * a ^ 3) : 0 ≤ Z T k := by
  let d : ℝ := s * a
  let c : ℝ := μ * a ^ 2 / 4
  have hT : 0 ≤ T := (mul_nonneg hs.le hM.le).trans hsT
  have ham : a ≤ M := by
    rw [← hinit]
    exact (neg_le_abs _).trans ((abs_apply_le _ _).trans (hZb 0 ⟨le_rfl, hT⟩))
  have hd : 0 < d := mul_pos hs ha
  have hdT : d ≤ T := (mul_le_mul_of_nonneg_left ham hs.le).trans hsT
  have hMd : M * d ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ham hs.le) hM.le
    dsimp [d] at h ⊢
    nlinarith
  have hct : 0 < c := by dsimp [c]; positivity
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  have hsub : Icc (0 : ℝ) d ⊆ Icc 0 T := Icc_subset_Icc_right hdT
  have hcZ (j : ℕ) : ContinuousOn (fun t => -(Z t j)) (Icc 0 d) :=
    (((coord j).continuous.comp_continuousOn hZc).neg).mono hsub
  have hright : ∀ t ∈ Icc 0 d, a / 2 ≤ -(Z t (k + 1)) := by
    have hliner : ∀ t, HasDerivWithinAt (fun u : ℝ => -a + 4 * M ^ 2 * u)
        (4 * M ^ 2) (Ici t) t := fun t => by
      simpa using ((hasDerivWithinAt_id t (Ici t)).const_mul (4 * M ^ 2)).const_add (-a)
    have h := image_le_of_deriv_right_le_deriv_boundary (f := fun t => Z t (k + 1))
      (a := 0) (b := d) (((coord (k + 1)).continuous.comp_continuousOn hZc).mono hsub)
      (fun t ht => by
        have hmem : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le hdT⟩
        exact (hasDerivWithinAt_coord (hZ t (Ico_subset_Icc_self hmem)) (k + 1)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hmem))
      (B := fun t => -a + 4 * M ^ 2 * t) (B' := fun _ => 4 * M ^ 2)
      (by linarith)
      (continuousOn_const.add (continuousOn_const.mul continuous_id.continuousOn))
      (fun t _ => hliner t)
      (fun t ht => (le_abs_self _).trans (valley_norm_bound hμ.le hμ1
        (hZb t (hsub (Ico_subset_Icc_self ht))) (k + 1)))
    intro t ht
    have ht' := h ht
    have hu := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 4 * M ^ 2 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hsM ha.le
    dsimp [d] at hu
    nlinarith
  by_contra! hZT
  have hneg := valley_affine (x := fun t => -(Z t k)) (x' := fun t => -(F μ (Z t) k))
    hM hct hd hMd (hcZ k) (valley_right_deriv hZ hdT k)
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have htT := hsub htc
      have href : 0 ≤ -(Z t k) := by
        by_contra! hp
        have hz : 0 ≤ Z t k := by linarith
        have hn := valley_sign hμ.le htT.2 (fun u hu =>
          (hZ u ⟨ht.1.trans hu.1, hu.2⟩).mono (Icc_subset_Icc_left ht.1)) k hz
        exact (not_le_of_gt hZT) hn
      have hprev : -prev (Z t) k ≤ M := by
        cases k with
        | zero => simpa using hM.le
        | succ j =>
          rw [prev_succ]
          exact (neg_le_abs _).trans ((abs_apply_le _ _).trans (hZb t htT))
      have hprod := mul_le_mul_of_nonneg_right hprev href
      have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ a / 2) (hright t htc) 2
      have hw := mul_le_mul_of_nonneg_left hsquare hμ.le
      simp only [F_apply]
      dsimp [c]
      nlinarith)
    (by dsimp [c, d]; convert hsmall using 1; ring)
  exact (not_le_of_gt hZT) (valley_sign hμ.le hdT (fun t ht =>
    (hZ t ⟨hd.le.trans ht.1, ht.2⟩).mono (Icc_subset_Icc_left hd.le)) k (by linarith))

/-- A quantitative form of arbitrarily deep cubic valleys, written without division. -/
def HasCubicValleys (z : L2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, 0 < -(z (k + 1)) ∧
    -(z k) ≤ ε * (-(z (k + 1))) ^ 3

/-- The solution acquires arbitrarily far-out nonnegative coordinates at every
positive time of existence. The proof can use any interval-wise norm bound. -/
theorem cubic_valleys_create_barriers {μ T M : ℝ} {Z : ℝ → L2}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hM : 0 < M)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hZb : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ M) (hval : HasCubicValleys (Z 0)) :
    ∀ N : ℕ, ∃ k ≥ N, 0 ≤ Z T k := by
  let s : ℝ := min (T / M) (1 / (8 * M ^ 2))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsT : s * M ≤ T := (le_div_iff₀ hM).mp (min_le_left _ _)
  have hsM : 8 * M ^ 2 * s ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 8 * M ^ 2 by positivity)).mp (min_le_right (T / M) (1 / (8 * M ^ 2)))
    simpa [s, mul_comm] using h
  intro N
  obtain ⟨k, hk, ha, hk'⟩ := hval (μ * s / 8) (by positivity) N
  exact ⟨k, hk, valley_flip hμ hμ1 hM hs hsT hsM hZ hZb k ha rfl hk'⟩


/-- The boundedness hypothesis follows from continuity on a compact time interval. -/
theorem cubic_valleys_create_barriers_of_solution {μ T : ℝ} {Z : ℝ → L2}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hval : HasCubicValleys (Z 0)) :
    ∀ N : ℕ, ∃ k ≥ N, 0 ≤ Z T k := by
  have hc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  obtain ⟨m, hm⟩ := isCompact_Icc.bddAbove_image hc.norm
  let M := max m 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact cubic_valleys_create_barriers hμ hμ1 hT hM hZ
    (fun t ht => (hm (mem_image_of_mem (fun s => ‖Z s‖) ht)).trans (le_max_left _ _)) hval


/-- A short local existence interval for arbitrary critical data, by the same cutoff solver. -/
theorem valley_local_solution {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (Z0 : L2) :
    ∃ d > (0 : ℝ), ∃ U : ℝ → L2, U 0 = Z0 ∧
      ∀ t ∈ Icc 0 d, HasDerivWithinAt U (F μ (U t)) (Icc 0 d) t := by
  let R := ‖Z0‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let d := 1 / (4 * R ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨U, hU0, hU⟩ := exists_cut_sol hμ hμ1 hR Z0 hd.le
  refine ⟨d, hd, U, hU0, fun t ht => ?_⟩
  have hdR : 4 * R ^ 2 * d = 1 := by
    dsimp [d]
    field_simp [ne_of_gt hR]
  have hdiff := (convex_Icc (0 : ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le
    hU (fun s _ => norm_G_le hμ hμ1 hR (U s)) (left_mem_Icc.2 hd.le) ht
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hdiff
  have hdiff' : ‖U t - U 0‖ ≤ 1 :=
    hdiff.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq hdR)
  have hbound : ‖U t‖ ≤ R := by
    calc
      ‖U t‖ = ‖(U t - U 0) + U 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖U t - U 0‖ + ‖U 0‖ := norm_add_le _ _
      _ ≤ R := by rw [hU0] at hdiff' ⊢; dsimp [R]; linarith
  simpa [G, cut_eq_self hR hbound] using hU t ht

/-- An autonomous solution can be joined at a positive time to a translated global solution. -/
theorem valley_join_solutions {μ d : ℝ} (hd : 0 < d) {U V : ℝ → L2}
    (hU : ∀ t ∈ Icc 0 d, HasDerivWithinAt U (F μ (U t)) (Icc 0 d) t)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (F μ (V t)) (Ici 0) t)
    (hV0 : V 0 = U d) :
    ∃ Z : ℝ → L2, Z 0 = U 0 ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t := by
  let Z : ℝ → L2 := fun t => if t ≤ d then U t else V (t - d)
  have hleft : EqOn U Z (Icc 0 d) := fun t ht => (if_pos ht.2).symm
  have hright : EqOn (fun t => V (t - d)) Z (Ici d) := by
    intro t ht
    by_cases h : t ≤ d
    · have heq : t = d := h.antisymm ht
      subst t
      simp [Z, hV0]
    · simp [Z, h]
  have hLd : ∀ t ∈ Icc 0 d, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 d) t := by
    intro t ht
    rw [← hleft ht]
    exact (hU t ht).congr (fun s hs => (hleft hs).symm) (hleft ht).symm
  have hRd : ∀ t ∈ Ici d, HasDerivWithinAt Z (F μ (Z t)) (Ici d) t := by
    intro t ht
    have hh := hV (t - d) (sub_nonneg.mpr ht)
    have hsub : HasDerivWithinAt (fun s : ℝ => s - d) 1 (Ici d) t :=
      (hasDerivWithinAt_id t _).sub_const d
    have hmaps : MapsTo (fun s : ℝ => s - d) (Ici d) (Ici 0) :=
      fun s hs => mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hs))
    have hh' : HasDerivWithinAt (fun s => V (s - d)) (F μ (V (t - d))) (Ici d) t := by
      simpa [Function.comp_def] using hh.scomp t hsub hmaps
    rw [← hright ht]
    exact hh'.congr (fun s hs => (hright hs).symm) (hright ht).symm
  refine ⟨Z, (hleft (left_mem_Icc.2 hd.le)).symm, fun t ht => ?_⟩
  rcases lt_trichotomy t d with h | h | h
  · exact (hLd t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Iio d, isOpen_Iio, h, fun s hs => ⟨hs.2, hs.1.le⟩⟩)
  · subst t
    rw [← Icc_union_Ici_eq_Ici hd.le]
    exact (hLd d (right_mem_Icc.2 hd.le)).union (hRd d (mem_Ici.mpr le_rfl))
  · exact (hRd t (mem_Ici.mpr h.le)).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Ioi d, isOpen_Ioi, h, fun s hs => mem_Ici.mpr (mem_Ioi.mp hs.1).le⟩)

/-- Given the nonnegative-shell barrier theorem, the local activation argument yields
a global solution for each cubic-valley datum, even when all shells start strictly negative. -/
theorem cubic_valleys_global_of_barriers {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hbarrier : ∀ z : L2, (∀ N : ℕ, ∃ k ≥ N, 0 ≤ z k) →
      ∃ Z : ℝ → L2, Z 0 = z ∧
        ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t)
    (Z0 : L2) (hval : HasCubicValleys Z0) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t := by
  obtain ⟨d, hd, U, hU0, hU⟩ := valley_local_solution hμ.le hμ1 Z0
  obtain ⟨V, hV0, hV⟩ := hbarrier (U d)
    (cubic_valleys_create_barriers_of_solution hμ hμ1 hd hU (by simpa only [hU0] using hval))
  obtain ⟨Z, hZ0, hZ⟩ := valley_join_solutions hd hU hV hV0
  exact ⟨Z, hZ0.trans hU0, hZ⟩

/-- Deep cubic valleys suffice for a unique global solution. -/
theorem cubic_valleys_global {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (Z0 : L2)
    (hval : HasCubicValleys Z0) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧ (∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) ∧
      ∀ W : ℝ → L2, W 0 = Z0 →
        (∀ t, 0 ≤ t → HasDerivWithinAt W (F μ (W t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → W t = Z t := by
  obtain ⟨Z, hZ0, hZ⟩ := cubic_valleys_global_of_barriers hμ hμ1 (barrier_global hμ hμ1) Z0 hval
  exact ⟨Z, hZ0, hZ, fun W hW0 hW => global_unique hμ.le hμ1 hW hZ (hW0.trans hZ0.symm)⟩

private def valleyMagnitude (n : ℕ) : ℝ :=
  let q : ℝ := 1 / ((n / 2 : ℕ) + 1 : ℝ)
  if n % 2 = 0 then q ^ 4 else q

private lemma valleyMagnitude_pos (n : ℕ) : 0 < valleyMagnitude n := by
  unfold valleyMagnitude
  split <;> positivity

private lemma valleyMagnitude_le (n : ℕ) : valleyMagnitude n ≤ 2 / ((n : ℝ) + 1) := by
  let q : ℝ := 1 / ((n / 2 : ℕ) + 1 : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hq2 : q ^ 2 ≤ q := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hq1 hq.le
  have hq4 : q ^ 4 ≤ q := by
    rw [show q ^ 4 = q ^ 2 * q ^ 2 by ring]
    exact (mul_le_mul hq2 hq2 (sq_nonneg q) hq.le).trans (by simpa [pow_two] using hq2)
  have hnat : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  have hcast : (n : ℝ) + 1 ≤ 2 * ((n / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast hnat
  have hdiv : q ≤ 2 / ((n : ℝ) + 1) := by
    dsimp [q]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hcast)
  unfold valleyMagnitude
  split
  · exact hq4.trans hdiv
  · exact hdiv

/-- An everywhere-negative critical datum with arbitrarily deep valleys:
the even shell `2j` has magnitude `(j+1)⁻⁴`, the odd shell `2j+1`
has magnitude `(j+1)⁻¹`. -/
def strictNegativeValleyDatum : L2 := ⟨fun n => -valleyMagnitude n, by
  change Memℓp (fun n : ℕ => -valleyMagnitude n) 2
  rw [memℓp_two_iff]
  have hS := (summable_nat_add_iff 1).2
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  have hS' : Summable (fun n : ℕ => (2 / ((n : ℝ) + 1)) ^ 2) := by
    refine (hS.mul_left 4).congr (fun n => ?_)
    norm_num [Nat.cast_add, div_pow, div_eq_mul_inv, mul_pow, inv_pow]
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hS'
  rw [neg_sq]
  exact pow_le_pow_left₀ (valleyMagnitude_pos n).le (valleyMagnitude_le n) 2⟩

theorem strictNegativeValleyDatum_neg (n : ℕ) : strictNegativeValleyDatum n < 0 :=
  neg_neg_of_pos (valleyMagnitude_pos n)

theorem strictNegativeValleyDatum_cubic : HasCubicValleys strictNegativeValleyDatum := by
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
  have heven : valleyMagnitude (2 * j) = q ^ 4 := by
    simp [valleyMagnitude, q, show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega]
  have hodd : valleyMagnitude (2 * j + 1) = q := by
    simp [valleyMagnitude, q, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + 1) / 2 = j by omega]
  refine ⟨2 * j, by omega, ?_, ?_⟩
  · change 0 < -(-valleyMagnitude (2 * j + 1))
    simpa only [neg_neg, hodd] using hq0
  · change -(-valleyMagnitude (2 * j)) ≤ ε * (-(-valleyMagnitude (2 * j + 1))) ^ 3
    simp only [neg_neg, heven, hodd]
    calc
      q ^ 4 = q * q ^ 3 := by ring
      _ ≤ ε * q ^ 3 := mul_le_mul_of_nonneg_right hq (by positivity)

end Obukhov
