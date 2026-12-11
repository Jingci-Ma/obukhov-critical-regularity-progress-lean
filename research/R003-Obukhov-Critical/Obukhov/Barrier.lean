import Obukhov.Lyapunov

/-!
# Global regularity behind arbitrarily far nonnegative shells

We use an unweighted critical tail behind a shell whose sign stays nonnegative,
and the conserved geometric energy to bound the remaining finite head.
-/

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section

namespace Obukhov

private def barrierQuad (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2) : ℝ :=
  ⟪wmul β hβ z, z⟫_ℝ

private lemma barrierQuad_eq (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2) :
    barrierQuad β hβ z = ∑' k, β k * z k ^ 2 := by
  rw [barrierQuad, inner_wmul]
  congr 1
  funext k
  ring

private lemma barrierQuad_summable (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) (z : L2) :
    Summable (fun k => β k * z k ^ 2) := by
  simpa [pow_two, mul_assoc] using summable_wsq β hβ z z

private lemma barrierQuad_deriv {μ R T : ℝ} {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (G μ R (Z t)) (Icc 0 T) t)
    (β : ℕ → ℝ) (hβ : ∀ k, |β k| ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => barrierQuad β hβ (Z u))
      (2 * ((cfac R (Z t)) ^ 2 * ⟪wmul β hβ (Z t), F μ (Z t)⟫_ℝ)) (Icc 0 T) t := by
  let D := wmul β hβ
  have h1 := hZ t ht
  have hD : HasDerivWithinAt (fun u => D (Z u)) (D (G μ R (Z t))) (Icc 0 T) t := by
    simpa [Function.comp_def] using D.hasFDerivAt.comp_hasDerivWithinAt t h1
  have h2 := hD.inner ℝ h1
  have e : ⟪D (Z t), G μ R (Z t)⟫_ℝ + ⟪D (G μ R (Z t)), Z t⟫_ℝ =
      2 * ((cfac R (Z t)) ^ 2 * ⟪D (Z t), F μ (Z t)⟫_ℝ) := by
    rw [show ⟪D (G μ R (Z t)), Z t⟫_ℝ = ⟪D (Z t), G μ R (Z t)⟫_ℝ from
      inner_wmul_symm β hβ (G μ R (Z t)) (Z t), G_eq, real_inner_smul_right]
    ring
  rw [e] at h2
  exact h2

private def unitTail (K : ℕ) : ℕ → ℝ := tailWt 1 (K + 1)

private lemma unitTail_eq (K k : ℕ) : unitTail K k = if K < k then 1 else 0 := by
  simp [unitTail, tailWt, Nat.succ_le_iff]

private lemma abs_unitTail (K : ℕ) : ∀ k, |unitTail K k| ≤ 1 :=
  abs_tailWt_le zero_le_one le_rfl (K + 1)

private lemma unitTail_nonneg (K k : ℕ) : 0 ≤ unitTail K k := by
  rw [unitTail_eq]
  split <;> norm_num

private def critTail (K : ℕ) (z : L2) : ℝ := barrierQuad (unitTail K) (abs_unitTail K) z

private lemma critTail_sq_le {K k : ℕ} (hk : K < k) (z : L2) :
    z k ^ 2 ≤ critTail K z := by
  simpa [critTail, barrierQuad, unitTail_eq, hk] using
    finset_le_inner_wmul_self (unitTail K) (abs_unitTail K) (unitTail_nonneg K) z {k}

private lemma critTail_eq_shift (K : ℕ) (z : L2) :
    critTail K z = ∑' n, z (n + (K + 1)) ^ 2 := by
  rw [critTail, barrierQuad_eq]
  have h := (barrierQuad_summable (unitTail K) (abs_unitTail K) z).sum_add_tsum_nat_add (K + 1)
  have h0 : (∑ k ∈ Finset.range (K + 1), unitTail K k * z k ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : ¬ K < k := by have := Finset.mem_range.mp hk; omega
    simp [unitTail_eq, hk']
  rw [h0, zero_add] at h
  rw [← h]
  congr 1
  funext n
  simp [unitTail_eq, show K < n + (K + 1) by omega]

private lemma critTail_small (z : L2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ K ≥ N, critTail K z < ε := by
  have h := (summable_sq z).hasSum.tendsto_sum_nat
  have h' : ∀ᶠ n : ℕ in atTop, (∑' k, z k ^ 2) - ε < ∑ k ∈ Finset.range n, z k ^ 2 :=
    h.eventually (eventually_gt_nhds (sub_lt_self _ hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h'
  refine ⟨N, fun K hK => ?_⟩
  rw [critTail_eq_shift]
  have he := (summable_sq z).sum_add_tsum_nat_add (K + 1)
  have he' := hN (K + 1) (by omega)
  linarith

private lemma critTail_inner_le {μ B : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hB : 0 ≤ B)
    {K : ℕ} {z : L2} (hK : 0 ≤ z K) (hq : critTail K z ≤ B ^ 2) :
    ⟪wmul (unitTail K) (abs_unitTail K) z, F μ z⟫_ℝ ≤ B * critTail K z := by
  rw [inner_wmul_F]
  let b := unitTail K
  have hs : Summable (fun k => (μ * b k - b (k+1)) * (z k * z (k+1)^2)) := by
    refine Summable.of_norm_bounded ((summable_mul_sq_succ z).abs.mul_left 2) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hm : |μ * b k - b (k+1)| ≤ 2 := calc
      _ ≤ |μ * b k| + |b (k+1)| := abs_sub _ _
      _ = μ * |b k| + |b (k+1)| := by rw [abs_mul, abs_of_nonneg hμ0]
      _ ≤ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (abs_unitTail K k) hμ0
        linarith [abs_unitTail K (k+1)]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hs' : Summable (fun k => b k * z k ^ 2) := barrierQuad_summable b (abs_unitTail K) z
  have hs'' := (summable_nat_add_iff 1).2 hs'
  have hShift : (∑' k, b (k+1) * z (k+1)^2) = critTail K z := by
    have hc := hs'.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, show b 0 = 0 by simp [b, unitTail_eq], zero_mul, zero_add] at hc
    rw [critTail, barrierQuad_eq]
    exact hc
  rw [← hShift, ← tsum_mul_left]
  refine hs.tsum_le_tsum (fun k => ?_) (hs''.mul_left B)
  change (μ * b k - b (k+1)) * (z k * z (k+1)^2) ≤ B * (b (k+1) * z (k+1)^2)
  by_cases hlt : K < k
  · have hb : b k = 1 := by simp [b, unitTail_eq, hlt]
    have hb' : b (k+1) = 1 := by simp [b, unitTail_eq, show K < k+1 by omega]
    have hab : -z k ≤ B := le_of_sq_le_sq' hB (by simpa using (critTail_sq_le hlt z).trans hq)
    have hprod : (μ-1) * z k ≤ B := by
      calc
        _ = (1-μ) * (-z k) := by ring
        _ ≤ (1-μ) * B := mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hμ1)
        _ ≤ _ := by nlinarith [mul_nonneg hμ0 hB]
    rw [hb, hb', mul_one, one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  · by_cases heq : k = K
    · subst k
      simp only [b, unitTail_eq, lt_self_iff_false, if_false, Nat.lt_succ_self, if_true, mul_zero,
        zero_sub, one_mul]
      exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hK (sq_nonneg _))).trans
        (mul_nonneg hB (sq_nonneg _))
    · have hlt' : ¬ K < k+1 := by omega
      simp [b, unitTail_eq, hlt, hlt']

private lemma phys_abs {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (k : ℕ) : |μ ^ k| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg hμ0 _)]
  exact pow_le_one₀ hμ0 hμ1

private lemma phys_inner_eq {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : L2) :
    ⟪wmul (fun k => μ ^ k) (phys_abs hμ0 hμ1) z, F μ z⟫_ℝ = 0 := by
  rw [inner_wmul_F]
  simp [pow_succ', sub_self]

private lemma combine_quad {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (K : ℕ) (z : L2) :
    μ ^ K * ‖z‖ ^ 2 ≤ barrierQuad (fun k => μ ^ k) (phys_abs hμ0 hμ1) z + critTail K z := by
  rw [barrierQuad_eq, critTail, barrierQuad_eq, norm_sq_eq_tsum, ← tsum_mul_left,
    ← (barrierQuad_summable (fun k => μ ^ k) (phys_abs hμ0 hμ1) z).tsum_add
      (barrierQuad_summable (unitTail K) (abs_unitTail K) z)]
  refine ((summable_sq z).mul_left (μ ^ K)).tsum_le_tsum (fun k => ?_)
    ((barrierQuad_summable (fun k => μ ^ k) (phys_abs hμ0 hμ1) z).add
      (barrierQuad_summable (unitTail K) (abs_unitTail K) z))
  have h : μ ^ K ≤ μ ^ k + unitTail K k := by
    by_cases hk : K < k
    · rw [unitTail_eq, if_pos hk]
      linarith [pow_le_one₀ hμ0 hμ1 (n := K), pow_nonneg hμ0 k]
    · rw [unitTail_eq, if_neg hk, add_zero]
      exact pow_le_pow_of_le_one hμ0 hμ1 (not_lt.mp hk)
  simpa [add_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg (z k))

theorem barrier_exists_on {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T) (z0 : L2)
    (hsign : ∀ N : ℕ, ∃ K ≥ N, 0 ≤ z0 K) :
    ∃ Z : ℝ → L2, Z 0 = z0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t := by
  let B : ℝ := 1 / (4 * (1 + T))
  have hB : 0 < B := by dsimp [B]; positivity
  have hBT : 4 * B * T ≤ 1 := by
    have hden : 0 < 4 * (1 + T) := by positivity
    dsimp [B]
    rw [show 4 * (1 / (4*(1+T))) * T = (4*T) / (4*(1+T)) by ring, div_le_one hden]
    linarith
  obtain ⟨N, hN⟩ := critTail_small z0 (show 0 < B^2/4 by positivity)
  obtain ⟨K, hKN, hK⟩ := hsign N
  let P : L2 → ℝ := barrierQuad (fun k => μ ^ k) (phys_abs hμ.le hμ1)
  have hRhs : 0 ≤ ‖z0‖ ^ 2 + B ^ 2 := by positivity
  let C : ℝ := (‖z0‖ ^ 2 + B ^ 2) / μ ^ K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let R : ℝ := Real.sqrt C + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨Z, hZ0, hZ⟩ := exists_cut_sol hμ.le hμ1 hR z0 hT
  have hZn : ∀ t ∈ Icc 0 T, 0 ≤ Z t K := coord_nonneg hμ.le hR hT hZ K (by rwa [hZ0])
  have hPderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => P (Z s)) 0 (Icc 0 T) t := by
    intro t ht
    simpa [P, phys_inner_eq hμ.le hμ1] using
      barrierQuad_deriv hZ (fun k => μ ^ k) (phys_abs hμ.le hμ1) ht
  have hP : ∀ t ∈ Icc 0 T, P (Z t) ≤ P z0 := by
    intro t ht
    rw [← hZ0]
    exact image_le_of_deriv_right_le_deriv_boundary (fun s hs => (hPderiv s hs).continuousWithinAt)
      (fun s hs => (hPderiv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (B := fun _ => P (Z 0)) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun s _ => hasDerivWithinAt_const _ _ _) (fun _ _ => le_rfl) ht
  let Q : ℝ → ℝ := fun t => critTail K (Z t)
  let Q' : ℝ → ℝ := fun t => 2 * ((cfac R (Z t)) ^ 2 *
    ⟪wmul (unitTail K) (abs_unitTail K) (Z t), F μ (Z t)⟫_ℝ)
  have hQderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q' t) (Icc 0 T) t :=
    fun t ht => barrierQuad_deriv hZ (unitTail K) (abs_unitTail K) ht
  have hFence : ∀ t ∈ Icc 0 T, B^2/4 + 3*B^3*t ≤ B^2 := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 4*B by positivity)
    have h2 : 4*B*t ≤ 1 := h1.trans hBT
    nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h2)]
  have hQ : ∀ t ∈ Icc 0 T, Q t ≤ B ^ 2 := by
    intro t ht
    apply le_trans ?_ (hFence t ht)
    apply image_le_of_deriv_right_lt_deriv_boundary
      (f := Q) (f' := Q') (a := 0) (b := T)
      (B := fun s => B^2/4 + 3*B^3*s) (B' := fun _ => 3*B^3)
      (fun s hs => (hQderiv s hs).continuousWithinAt)
      (fun s hs => (hQderiv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
    · simpa [Q, hZ0] using (hN K hKN).le
    · intro s
      simpa using ((hasDerivAt_id s).const_mul (3*B^3)).const_add (B^2/4)
    · intro s hs he
      have hs' := Ico_subset_Icc_self hs
      have hq : Q s ≤ B^2 := he.le.trans (hFence s hs')
      have hinner := critTail_inner_le hμ.le hμ1 hB.le (hZn s hs') hq
      have hProd : B * Q s ≤ B^3 := by nlinarith [mul_le_mul_of_nonneg_left hq hB.le]
      have hc0 := sq_nonneg (cfac R (Z s))
      have hc : cfac R (Z s) ^ 2 ≤ 1 := by
        nlinarith [cfac_le_one hR (Z s), (cfac_pos hR (Z s)).le]
      have hInner' : ⟪wmul (unitTail K) (abs_unitTail K) (Z s), F μ (Z s)⟫_ℝ ≤ B^3 :=
        hinner.trans hProd
      have hmult := mul_le_mul_of_nonneg_left hInner' hc0
      have hmult' := mul_le_mul_of_nonneg_right hc (show 0 ≤ B^3 by positivity)
      dsimp [Q']
      nlinarith [show 0 < B^3 by positivity]
    · exact ht
  refine ⟨Z, hZ0, fun t ht => ?_⟩
  have hSum := combine_quad hμ.le hμ1 K (Z t)
  have hPS : P z0 ≤ ‖z0‖ ^ 2 := inner_wmul_self_le _ _ _
  have hSq : ‖Z t‖ ^ 2 ≤ C := by
    apply (le_div_iff₀ (pow_pos hμ K)).mpr
    rw [mul_comm]
    exact hSum.trans (add_le_add ((hP t ht).trans hPS) (hQ t ht))
  have hnorm : ‖Z t‖ ≤ R := by
    have hs : ‖Z t‖ ≤ Real.sqrt C := le_of_sq_le_sq' (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt hC])
    dsimp [R]
    linarith
  have hcf : cfac R (Z t) = 1 := by simp [cfac, max_eq_left hnorm, hR.ne']
  have hd := hZ t ht
  rwa [G_eq, hcf, one_pow, one_smul] at hd

theorem barrier_global {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (z0 : L2)
    (hsign : ∀ N : ℕ, ∃ K ≥ N, 0 ≤ z0 K) :
    ∃ Z : ℝ → L2, Z 0 = z0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t := by
  choose S hS0 hS using fun n : ℕ =>
    barrier_exists_on hμ hμ1 (Nat.cast_nonneg n) z0 hsign
  have agree : ∀ n m : ℕ, ∀ t ∈ Icc (0 : ℝ) (min (n : ℝ) m), S n t = S m t := by
    intro n m
    apply unique hμ.le hμ1 (T := min (n : ℝ) m)
    · intro t ht
      exact (hS n t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).mono
        (Icc_subset_Icc_right (min_le_left _ _))
    · intro t ht
      exact (hS m t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).mono
        (Icc_subset_Icc_right (min_le_right _ _))
    · rw [hS0, hS0]
  let N : ℝ → ℕ := fun t => ⌈t⌉₊ + 1
  have hN : ∀ t, t < (N t : ℝ) := by
    intro t
    have := Nat.le_ceil t
    simp only [N]; push_cast; linarith
  refine ⟨fun t => S (N t) t, hS0 _, fun t ht => ?_⟩
  set n := N t with hn
  have heq : ∀ s ∈ Icc (0 : ℝ) n, S (N s) s = S n s := fun s hs =>
    agree (N s) n s ⟨hs.1, le_min (hN s).le hs.2⟩
  have h1 : HasDerivWithinAt (S n) (F μ (S n t)) (Icc 0 n) t := hS n t ⟨ht, (hN t).le⟩
  have h2 : HasDerivWithinAt (fun s => S (N s) s) (F μ (S n t)) (Icc 0 n) t :=
    h1.congr (fun s hs => heq s hs) (heq t ⟨ht, (hN t).le⟩)
  have hmem : Icc (0 : ℝ) n ∈ nhdsWithin t (Ici 0) :=
    mem_nhdsWithin.2 ⟨Iio (n : ℝ), isOpen_Iio, hN t, fun s hs => ⟨hs.2, le_of_lt hs.1⟩⟩
  exact h2.mono_of_mem_nhdsWithin hmem

theorem barrier_global_unique {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (z0 : L2)
    (hsign : ∀ N : ℕ, ∃ K ≥ N, 0 ≤ z0 K) :
    ∃ Z : ℝ → L2, Z 0 = z0 ∧ (∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) ∧
      ∀ W : ℝ → L2, W 0 = z0 →
        (∀ t, 0 ≤ t → HasDerivWithinAt W (F μ (W t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → W t = Z t := by
  obtain ⟨Z, hZ0, hZ⟩ := barrier_global hμ hμ1 z0 hsign
  exact ⟨Z, hZ0, hZ, fun W hW0 hW => global_unique hμ.le hμ1 hW hZ (hW0.trans hZ0.symm)⟩

end Obukhov

