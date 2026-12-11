import Obukhov.TerminalGlue

/-! A uniform coordinate bound gives a backward lifespan independent of the
critical norm. This lets finite critical approximants serve as bounded
references without constructing an ODE solver in a new Banach space. -/

open Set Metric
open scoped Topology NNReal
noncomputable section
namespace Obukhov

private def seqSup (z : L2) : ℝ := sSup (range (fun n : ℕ => |z n|))

private lemma seqSup_bdd (z : L2) : BddAbove (range (fun n : ℕ => |z n|)) :=
  ⟨‖z‖, by rintro _ ⟨n,rfl⟩; exact abs_apply_le z n⟩

private lemma abs_le_seqSup (z : L2) (n : ℕ) : |z n| ≤ seqSup z :=
  le_csSup (seqSup_bdd z) (mem_range_self n)

private lemma seqSup_le {z : L2} {B : ℝ} (h : ∀ n, |z n| ≤ B) : seqSup z ≤ B :=
  csSup_le (range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact h n)

private lemma seqSup_one_side (x y : L2) : seqSup x ≤ ‖x-y‖ + seqSup y := by
  apply seqSup_le
  intro n
  have h := abs_add_le ((x-y) n) (y n)
  have hxy : (x-y) n + y n = x n := by simp
  rw [hxy] at h
  exact h.trans (add_le_add (abs_apply_le _ _) (abs_le_seqSup y n))

private lemma seqSup_continuous : Continuous seqSup := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  apply abs_le.mpr
  constructor
  · have h := seqSup_one_side y x
    rw [norm_sub_rev] at h
    linarith
  · linarith [seqSup_one_side x y]

private lemma abs_prev_le_of_bound {z : L2} {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ n, |z n| ≤ B) (n : ℕ) : |prev z n| ≤ B := by
  cases n with
  | zero => simpa using hB
  | succ n => simpa using hz n

private lemma cut_coord_deriv_le {μ R B : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hR : 0 < R) (hB : 0 ≤ B) {z : L2} (hz : ∀ n, |z n| ≤ B) (n : ℕ) :
    |G μ R z n| ≤ 2 * B ^ 2 := by
  have hp : |prev z n * z n| ≤ B ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_prev_le_of_bound hB hz n) (hz n) (abs_nonneg _) hB
  have hq : (z (n+1)) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz (n+1)) 2
  have hf : |F μ z n| ≤ 2 * B ^ 2 := by
    rw [F_apply]
    calc
      _ ≤ |μ * z (n+1)^2| + |prev z n * z n| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (μ * z (n+1)^2) (-(prev z n * z n))
      _ ≤ 2 * B^2 := by
        rw [abs_of_nonneg (mul_nonneg hμ (sq_nonneg _))]
        have h := (mul_le_of_le_one_left (sq_nonneg (z (n+1))) hμ1).trans hq
        linarith
  have hc0 : 0 ≤ cfac R z ^ 2 := sq_nonneg _
  have hc1 : cfac R z ^ 2 ≤ 1 := by
    nlinarith [cfac_le_one hR z, (cfac_pos hR z).le]
  simp only [G_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hf

private lemma cut_sup_bound {μ R M : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hR : 0 < R) (hM : 0 < M) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 (1/(16*M)),
      HasDerivWithinAt Z (G μ R (Z t)) (Icc 0 (1/(16*M))) t)
    (hinit : ∀ n, |Z 0 n| ≤ M) :
    ∀ t ∈ Icc 0 (1/(16*M)), ∀ n, |Z t n| ≤ 2*M := by
  let d : ℝ := 1/(16*M)
  have hdc : 0 < d := by dsimp [d]; positivity
  have hZc : ContinuousOn Z (Icc 0 d) := fun t ht => (hZ t ht).continuousWithinAt
  have hc := seqSup_continuous.comp_continuousOn hZc
  let H : Set ℝ := Icc 0 d ∩ (fun t => seqSup (Z t)) ⁻¹' Ici (2*M)
  have hH : IsCompact H := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hno : ¬ H.Nonempty := by
    intro hnon
    obtain ⟨τ, hτ, hmin⟩ := hH.exists_isLeast hnon
    have hsm (t : ℝ) (ht : t ∈ Ico 0 τ) (n : ℕ) : |Z t n| ≤ 2*M := by
      refine (abs_le_seqSup _ _).trans ?_
      by_contra! hh
      have htH : t ∈ H := ⟨⟨ht.1,ht.2.le.trans hτ.1.2⟩,hh.le⟩
      exact (not_le_of_gt ht.2) (hmin htH)
    have hτB : seqSup (Z τ) ≤ M + 8*M^2*τ := by
      apply seqSup_le
      intro n
      have hsub : Icc (0:ℝ) τ ⊆ Icc 0 d := Icc_subset_Icc_right hτ.1.2
      have hdisp := norm_image_sub_le_of_norm_deriv_right_le_segment
        (f := fun t => Z t n) (f' := fun t => G μ R (Z t) n) (a := 0) (b := τ)
        (((coord n).continuous.comp_continuousOn hZc).mono hsub)
        (fun t ht => by
          have hh := (hasDerivWithinAt_coord (hZ t (hsub (Ico_subset_Icc_self ht))) n).mono hsub
          exact hh.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (C := 8*M^2) (fun t ht => by
          simpa only [Real.norm_eq_abs, show 2*(2*M)^2 = 8*M^2 by ring] using
            cut_coord_deriv_le hμ hμ1 hR (mul_nonneg (by norm_num) hM.le) (hsm t ht) n)
        τ (right_mem_Icc.mpr hτ.1.1)
      have hdisp' : |Z τ n - Z 0 n| ≤ 8 * M ^ 2 * τ := by
        simpa only [Real.norm_eq_abs, sub_zero] using hdisp
      have hh := abs_add_le (Z τ n - Z 0 n) (Z 0 n)
      rw [sub_add_cancel] at hh
      linarith [hinit n]
    have hprod : 8*M^2*d = M/2 := by
      dsimp [d]
      field_simp
      ring
    have hu := mul_le_mul_of_nonneg_left hτ.1.2 (show 0 ≤ 8*M^2 by positivity)
    have hτlo : 2*M ≤ seqSup (Z τ) := hτ.2
    linarith
  intro t ht n
  refine (abs_le_seqSup _ _).trans ?_
  by_contra! hh
  exact hno ⟨t, ht, hh.le⟩

/-- A coordinate-bounded critical datum has a local solution on a time interval
depending only on the coordinate bound, with no dependence on its ℓ² norm. -/
theorem uniform_sup_local_solution {μ M : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 < M) (z : L2)
    (hz : ∀ n, |z n| ≤ M) :
    let d := 1/(16*M)
    ∃ U : ℝ → L2, U 0 = z ∧
      (∀ t ∈ Icc 0 d, HasDerivWithinAt U (F μ (U t)) (Icc 0 d) t) ∧
      ∀ t ∈ Icc 0 d, ∀ n, |U t n| ≤ 2*M := by
  let d := 1/(16*M)
  have hd : 0 < d := by dsimp [d]; positivity
  let B := ‖z‖ * Real.exp (2*M*d)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let R := B + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨U,hU0,hU⟩ := exists_cut_sol hμ hμ1 hR z hd.le
  have hSup := cut_sup_bound hμ hμ1 hR hM hU (by rwa [hU0])
  refine ⟨U,hU0,fun t ht => ?_,hSup⟩
  have hs : ‖U t‖^2 ≤ ‖U 0‖^2 * Real.exp (2*(2*M)*t) :=
    l2_bound hμ hμ1 hR hU (by positivity)
      (fun s hs n => (neg_le_abs _).trans (hSup s hs n)) t ht
  have hnorm : ‖U t‖ ≤ B := by
    apply le_of_sq_le_sq' hB
    dsimp [B]
    rw [mul_pow, ← Real.exp_nat_mul]
    rw [hU0] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hM.le]
  change HasDerivWithinAt U (F μ (U t)) (Icc 0 d) t
  simpa only [G, cut_eq_self hR (hnorm.trans (by dsimp [R]; linarith))] using hU t ht

/-- The same uniform lifespan is available backwards. -/
theorem uniform_sup_terminal_solution {μ M : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 < M) (T : ℝ) (z : L2)
    (hz : ∀ n, |z n| ≤ M) :
    let d := 1/(16*M)
    ∃ Y : ℝ → L2, Y T = z ∧
      (∀ t ∈ Icc (T-d) T, HasDerivWithinAt Y (F μ (Y t)) (Icc (T-d) T) t) ∧
      ∀ t ∈ Icc (T-d) T, ∀ n, |Y t n| ≤ 2*M := by
  let d := 1/(16*M)
  obtain ⟨U,hU0,hU,hUb⟩ := uniform_sup_local_solution hμ hμ1 hM (-z)
    (fun n => by simpa using hz n)
  let Y := fun t : ℝ => -U (T-t)
  have hmaps : MapsTo (fun t : ℝ => T-t) (Icc (T-d) T) (Icc 0 d) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  refine ⟨Y,by simp [Y,hU0],fun t ht => ?_,fun t ht n => ?_⟩
  · have hshift : HasDerivWithinAt (fun u : ℝ => T-u) (-1 : ℝ) (Icc (T-d) T) t :=
      (hasDerivWithinAt_id t _).const_sub T
    have h := ((hU (T-t) (hmaps ht)).scomp t hshift hmaps).neg
    change HasDerivWithinAt Y (F μ (Y t)) (Icc (T-d) T) t
    simpa [Y,Function.comp_def,Pi.neg_apply,F_neg_state] using h
  · simpa [Y] using hUb (T-t) (hmaps ht) n

end Obukhov
