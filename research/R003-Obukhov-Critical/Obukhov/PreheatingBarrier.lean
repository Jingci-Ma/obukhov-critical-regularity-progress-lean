import Obukhov.ExposurePhysical
import Obukhov.Valley

/-! A scalar Riccati lifespan bound for the negative tail behind a nonnegative shell. -/

open Set
open scoped InnerProductSpace

noncomputable section

namespace Obukhov

private lemma preheat_onClosed {μ T t : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ht : t < T) :
    ∀ u ∈ Icc 0 t, HasDerivWithinAt Z (F μ (Z u)) (Icc 0 t) u :=
  fun u hu => (hZ u ⟨hu.1, hu.2.trans_lt ht⟩).mono
    (fun _ hv => ⟨hv.1, hv.2.trans_lt ht⟩)

/-- With a nonnegative shell at the left boundary, the downstream negative amplitudes
are bounded by the scalar Riccati comparison. Only their initial maximum is needed. -/
theorem preheating_riccati_bound {μ T M : ℝ} (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {K : ℕ}
    (hK : 0 ≤ Z 0 K) (hdata : ∀ k, K < k → negPart (Z 0) k ≤ M)
    {t : ℝ} (ht : t ∈ Ico 0 T) (htM : M * t < 1) {k : ℕ} (hk : K < k) :
    negPart (Z t) k ≤ M / (1 - M * t) := by
  have hn : ∀ (n : ℕ) (u : ℝ), u ∈ Ico 0 T → M * u < 1 →
      negPart (Z u) (K+n) ≤ M/(1-M*u) := by
    intro n
    induction n with
    | zero =>
      intro u hu huM
      have hsign := valley_sign hμ hu.1 (preheat_onClosed hZ hu.2) K hK
      simp [negPart, max_eq_right (neg_nonpos.mpr hsign),
        div_nonneg hM (sub_nonneg.mpr huM.le)]
    | succ n ih =>
      intro u hu huM
      have hden (s : ℝ) (hs : s ≤ u) : 0 < 1-M*s :=
        sub_pos.mpr ((mul_le_mul_of_nonneg_left hs hM).trans_lt huM)
      apply max_le _ (div_nonneg hM (hden u le_rfl).le)
      by_cases hf : 0 ≤ Z u (K+(n+1))
      · exact (neg_nonpos.mpr hf).trans (div_nonneg hM (hden u le_rfl).le)
      let j := K+(n+1)
      change -(Z u j) ≤ M/(1-M*u)
      have hc := preheat_onClosed hZ hu.2
      have hsign (s : ℝ) (hs : s ∈ Icc 0 u) : 0 ≤ -(Z s j) := by
        by_contra! h
        have hsZ : 0 ≤ Z s j := by linarith
        have hcc : ∀ v ∈ Icc s u, HasDerivWithinAt Z (F μ (Z v)) (Icc s u) v :=
          fun v hv => (hc v ⟨hs.1.trans hv.1,hv.2⟩).mono
            (fun _ hw => ⟨hs.1.trans hw.1,hw.2⟩)
        exact hf (valley_sign hμ hs.2 hcc j hsZ)
      let g := fun s : ℝ => (1-M*s) * -(Z s j)
      have hg : ContinuousOn g (Icc 0 u) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn).mul
          (((coord j).continuous.comp_continuousOn
            (fun s hs => (hc s hs).continuousWithinAt)).neg)
      have hd' : ∀ s ∈ Ico 0 u, HasDerivWithinAt g
          ((-M) * -(Z s j) + (1-M*s) * -(F μ (Z s) j)) (Ici s) s := by
        intro s hs
        have h1 : HasDerivAt (fun v : ℝ => 1-M*v) (-M) s := by
          simpa using ((hasDerivAt_id s).const_mul M).const_sub 1
        have h2 := ((hasDerivWithinAt_coord (hc s (Ico_subset_Icc_self hs)) j).neg).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
        exact h1.hasDerivWithinAt.mul h2
      have hder : ∀ s ∈ Ico 0 u,
          (-M) * -(Z s j) + (1-M*s) * -(F μ (Z s) j) ≤ 0 := by
        intro s hs
        have hy := hsign s (Ico_subset_Icc_self hs)
        have hprev := ih s ⟨hs.1,hs.2.trans hu.2⟩
          ((mul_le_mul_of_nonneg_left hs.2.le hM).trans_lt huM)
        have hsden := hden s hs.2.le
        have hb : -(F μ (Z s) j) ≤ (M/(1-M*s)) * -(Z s j) := by
          calc
            _ ≤ (-(Z s (K+n))) * -(Z s j) := by
              have hj : j = (K+n)+1 := by omega
              rw [F_apply, show prev (Z s) j = Z s (K+n) by rw [hj,prev_succ]]
              nlinarith [mul_nonneg hμ (sq_nonneg (Z s (j+1)))]
            _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hprev) hy
        have he : (1-M*s)*(M/(1-M*s)) = M := by
          field_simp [hsden.ne']
        calc
          _ ≤ (-M) * -(Z s j) + (1-M*s) * ((M/(1-M*s)) * -(Z s j)) :=
            add_le_add_left (mul_le_mul_of_nonneg_left hb hsden.le) _
          _ = 0 := by rw [← mul_assoc,he]; ring
      have hgu := image_le_of_deriv_right_le_deriv_boundary hg hd'
        (B := fun _ => g 0) (B' := fun _ => 0) le_rfl continuousOn_const
        (fun s _ => hasDerivWithinAt_const _ _ _) hder (right_mem_Icc.mpr hu.1)
      apply (le_div_iff₀ (hden u le_rfl)).mpr
      rw [mul_comm]
      calc
        _ ≤ g 0 := hgu
        _ = -(Z 0 j) := by simp [g]
        _ ≤ negPart (Z 0) j := le_max_left _ _
        _ ≤ M := hdata j (by omega)
  have he : K+(k-K)=k := Nat.add_sub_of_le hk.le
  simpa [he] using hn (k-K) t ht htM

/-- A half-open solution extends beyond the horizon when the downstream negative
amplitudes behind one nonnegative shell have initial bound `M` with `M*T < 1`. -/
theorem extend_of_preheating_barrier {μ T M : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) (hM : 0 ≤ M) (hsmall : M*T < 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {K : ℕ} (hK : 0 ≤ Z 0 K)
    (hdata : ∀ k, K < k → negPart (Z 0) k ≤ M) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F μ (W t)) (Icc 0 S) t := by
  obtain ⟨E,hE,hphysical⟩ := preterminal_negPart_physical hμ hμ1 hZ
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r ≤ 1 := by
    dsimp [r]
    simpa using Real.sqrt_le_sqrt hμ1
  let L := max (E/r^K) (M/(1-M*T))
  have hL : 0 ≤ L := (div_nonneg hE (pow_nonneg hr.le _)).trans (le_max_left _ _)
  have hbound : ∀ t ∈ Ico 0 T, ∀ k, -(Z t k) ≤ L := by
    intro t ht k
    apply (le_max_left (-(Z t k)) 0).trans
    by_cases hk : k ≤ K
    · apply le_trans _ (le_max_left _ _)
      apply (le_div_iff₀ (pow_pos hr _)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 hk)
        (le_max_right _ _)).trans (hphysical t ht k)
    · apply le_trans _ (le_max_right _ _)
      have hmt := (mul_le_mul_of_nonneg_left ht.2.le hM).trans_lt hsmall
      refine (preheating_riccati_bound hμ.le hM hZ hK hdata ht hmt (not_le.mp hk)).trans ?_
      apply div_le_div_of_nonneg_left hM (sub_pos.mpr hsmall)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2.le hM) 1
  refine extend_of_preterminal_norm_bound hμ.le hμ1 hT hZ
    (M := Real.sqrt (‖Z 0‖ ^ 2 * Real.exp (2*L*T))) ?_
  intro t ht
  apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  have hcl := preheat_onClosed hZ ht.2
  have hc : ContinuousOn Z (Icc 0 t) := fun s hs => (hcl s hs).continuousWithinAt
  have h := le_mul_exp (y := fun s => ‖Z s‖ ^ 2)
    (y' := fun s => 2 * ⟪Z s, F μ (Z s)⟫_ℝ) (T := t) (c := 2*L)
    ((continuous_norm.comp_continuousOn hc).pow 2)
    (fun s hs => ((hcl s (Ico_subset_Icc_self hs)).norm_sq).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (fun s hs => by
      have he := inner_F_le μ hμ.le hμ1 (Z s) hL (hbound s ⟨hs.1, hs.2.trans ht.2⟩)
      nlinarith) t (right_mem_Icc.mpr ht.1)
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by positivity))) (sq_nonneg _))

private lemma preterminal_shift {μ T s : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hs : 0 ≤ s) :
    IsPreterminalSolution μ (T-s) (fun u => Z (s+u)) := by
  intro t ht
  have hmaps : MapsTo (fun u : ℝ => s+u) (Ico 0 (T-s)) (Ico 0 T) := by
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hinner : HasDerivWithinAt (fun u : ℝ => s+u) 1 (Ico 0 (T-s)) t :=
    (hasDerivWithinAt_id t _).const_add s
  simpa [Function.comp_def] using (hZ (s+t) (hmaps ht)).scomp t hinner hmaps

/-- A putative finite-time explosion requires a negative downstream amplitude of order
the inverse remaining time at every nonnegative shell, including any later flip. -/
theorem one_le_remaining_mul_preheating {μ T s M : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ B)
    (hs : s ∈ Ico 0 T) (hM : 0 ≤ M) {K : ℕ} (hK : 0 ≤ Z s K)
    (hdata : ∀ k, K < k → negPart (Z s) k ≤ M) :
    1 ≤ M * (T-s) := by
  by_contra! hsmall
  let U := fun u => Z (s+u)
  have hU : IsPreterminalSolution μ (T-s) U := preterminal_shift hZ hs.1
  have hT' : 0 < T-s := sub_pos.mpr hs.2
  have hUK : 0 ≤ U 0 K := by simpa [U] using hK
  have hUd : ∀ k, K < k → negPart (U 0) k ≤ M := by simpa [U] using hdata
  obtain ⟨S,hS,W,hWU,hW⟩ := extend_of_preheating_barrier hμ hμ1 hT' hM hsmall hU hUK hUd
  have hZc : ContinuousOn Z (Icc 0 s) :=
    fun t ht => ((preheat_onClosed hZ hs.2) t ht).continuousWithinAt
  have hWc : ContinuousOn W (Icc 0 S) := fun t ht => (hW t ht).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hWc
  apply hunbd
  refine ⟨max B C, fun t ht => ?_⟩
  by_cases hts : t ≤ s
  · exact (hB t ⟨ht.1,hts⟩).trans (le_max_left _ _)
  have hts' : t-s ∈ Ico 0 (T-s) := ⟨by linarith, by linarith [ht.2]⟩
  have hrewrite : W (t-s) = Z t := by
    have hh := hWU hts'
    change W (t-s) = U (t-s) at hh
    simpa [U, show s+(t-s)=t by ring] using hh
  rw [← hrewrite]
  exact (hC (t-s) ⟨hts'.1,hts'.2.trans hS |>.le⟩).trans (le_max_right _ _)

/-- Every strictly subthreshold amplitude is exceeded in the tail ahead of a
nonnegative shell on a putative finite-time singular trajectory. -/
theorem exists_downstream_preheating {μ T s M : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ B)
    (hs : s ∈ Ico 0 T) (hM : 0 ≤ M) {K : ℕ} (hK : 0 ≤ Z s K)
    (hsmall : M * (T-s) < 1) :
    ∃ k > K, M < negPart (Z s) k := by
  by_contra! hd
  exact (not_le_of_gt hsmall) (one_le_remaining_mul_preheating hμ hμ1 hZ hunbd hs hM hK hd)

end Obukhov
