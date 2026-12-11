import Obukhov.FrozenAheadFlux

/-! Exact signed finite-prefix production, with no sign premise on the prefix. -/
open Set MeasureTheory
open scoped BigOperators Topology
noncomputable section
namespace Obukhov

def prefixSq (m : ℕ) (z : L2) : ℝ :=
  ∑ k ∈ Finset.range (m+1), (z k)^2

def signedProduction (z : L2) (k : ℕ) : ℝ :=
  -(z k) * (z (k+1))^2

theorem prefixSq_sub_eq_integral {μ T : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (m : ℕ) :
    prefixSq m (Z v) - prefixSq m (Z u) =
      ∫ s in u..v, (2*(1-μ))*(∑ k ∈ Finset.range m, signedProduction (Z s) k)
        - 2*μ*signedProduction (Z s) m := by
  have hD : ∀ t ∈ Icc u v, HasDerivWithinAt Z (F μ (Z t)) (Icc u v) t :=
    fun t ht => (hZ t ⟨hu.trans ht.1, ht.2.trans_lt hv⟩).mono
      (fun _ hs => ⟨hu.trans hs.1,hs.2.trans_lt hv⟩)
  have hc : ContinuousOn Z (Icc u v) := fun t ht => (hD t ht).continuousWithinAt
  have hC (k : ℕ) : ContinuousOn (fun s => Z s k) (Icc u v) :=
    (coord k).continuous.comp_continuousOn hc
  have hp (k : ℕ) : ContinuousOn (fun s => signedProduction (Z s) k) (Icc u v) :=
    (hC k).neg.mul ((hC (k+1)).pow 2)
  have hE : ContinuousOn (fun s => prefixSq m (Z s)) (Icc u v) := by
    unfold prefixSq
    exact continuousOn_finset_sum _ (fun k _ => (hC k).pow 2)
  have hP : ContinuousOn (fun s => 2*(1-μ)*(∑ k ∈ Finset.range m, signedProduction (Z s) k)
      - 2*μ*signedProduction (Z s) m) (Icc u v) :=
    (continuousOn_const.mul (continuousOn_finset_sum _ (fun k _ => hp k))).sub
      (continuousOn_const.mul (hp m))
  have hder (s : ℝ) (hs : s ∈ Ioo u v) :
      HasDerivAt (fun t => prefixSq m (Z t))
        (2*(1-μ)*(∑ k ∈ Finset.range m, signedProduction (Z s) k)
          - 2*μ*signedProduction (Z s) m) s := by
    have hz := (hD s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hzsq (k : ℕ) : HasDerivAt (fun t => (Z t k)^2)
        (2 * Z s k * (F μ (Z s) k)) s := by
      have hdk := ((coord k).hasFDerivAt.comp_hasDerivAt s hz).pow 2
      simpa only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_assoc] using hdk
    clear hE hP
    induction m with
    | zero =>
        simpa [prefixSq, signedProduction, F_apply, prev_zero, mul_assoc,
          mul_comm, mul_left_comm] using hzsq 0
    | succ m ih =>
        have hh := ih.add (hzsq (m+1))
        have hf : (fun t => prefixSq (m+1) (Z t)) =
            (fun t => prefixSq m (Z t) + (Z t (m+1))^2) := by
          funext t
          simp only [prefixSq, Finset.sum_range_succ]
        rw [hf]
        convert hh using 1
        rw [Finset.sum_range_succ]
        simp only [signedProduction, F_apply, prev_succ]
        ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hE hder
    (hP.intervalIntegrable_of_Icc huv)).symm


def positiveProduction (z : L2) (k : ℕ) : ℝ :=
  negPart z k * (z (k+1))^2

/-- Early production is bounded separately crossing each shell's activation time.
The finite late positive production is the only additional upper bound needed.
The eventual signed boundary condition need only hold for each proper interval,
so this allows sign flips arbitrarily near the terminal time. -/
theorem critical_norm_sq_le_late_production {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {S : ℝ} (hS : S ∈ Ico 0 T)
    (τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    {early : ℕ → ℝ} (hearly : Summable early) (hearly0 : ∀ k, 0 ≤ early k)
    (hearly_cap : ∀ k, (∫ s in 0..min S (τ k), positiveProduction (Z s) k) ≤ early k)
    (hnear : ∀ᶠ m : ℕ in Filter.atTop, ∀ s ∈ Icc 0 S, Z s m ≤ 0)
    {C : ℝ}
    (hlate : ∀ m, (∑ k ∈ Finset.range m,
      ∫ s in min S (τ k)..S, positiveProduction (Z s) k) ≤ C) :
    ‖Z S‖^2 ≤ ‖Z 0‖^2 + 2*(1-μ)*((∑' k, early k)+C) := by
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht => ((hZ t ⟨ht.1,ht.2.trans_lt hS.2⟩).mono
      (fun _ hs => ⟨hs.1,hs.2.trans_lt hS.2⟩)).continuousWithinAt
  have hC (k : ℕ) : ContinuousOn (fun s => Z s k) (Icc 0 S) :=
    (coord k).continuous.comp_continuousOn hc
  have hp (k : ℕ) : ContinuousOn (fun s => signedProduction (Z s) k) (Icc 0 S) :=
    (hC k).neg.mul ((hC (k+1)).pow 2)
  have hpos (k : ℕ) : ContinuousOn (fun s => positiveProduction (Z s) k) (Icc 0 S) :=
  by
    unfold positiveProduction negPart
    have hh : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact (hh.comp_continuousOn ((hC k).neg.prodMk continuousOn_const)).mul ((hC (k+1)).pow 2)
  have hprod (k : ℕ) :
      (∫ s in 0..S, signedProduction (Z s) k) ≤
        early k + (∫ s in min S (τ k)..S, positiveProduction (Z s) k) := by
    let b := min S (τ k)
    have hb0 : 0 ≤ b := le_min hS.1 (hτ k)
    have hb : b ≤ S := min_le_left _ _
    have hsub := intervalIntegral.integral_mono_on (μ := volume) hS.1
      ((hp k).intervalIntegrable_of_Icc hS.1) ((hpos k).intervalIntegrable_of_Icc hS.1)
      (fun s _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg (Z s (k+1))))
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hpos k).mono (Icc_subset_Icc_right hb) |>.intervalIntegrable_of_Icc hb0)
      ((hpos k).mono (Icc_subset_Icc_left hb0) |>.intervalIntegrable_of_Icc hb)
    linarith only [hsub, he, hearly_cap k]
  have hlim : Filter.Tendsto (fun m : ℕ => prefixSq m (Z S)) Filter.atTop (𝓝 (‖Z S‖^2)) := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq (Z S)).hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  apply le_of_tendsto hlim
  filter_upwards [hnear] with m hm
  have hid := prefixSq_sub_eq_integral hZ le_rfl hS.1 hS.2 m
  rw [intervalIntegral.integral_sub
    ((continuousOn_const.mul (continuousOn_finset_sum (Finset.range m) (fun i _ => hp i))).intervalIntegrable_of_Icc hS.1)
    ((continuousOn_const.mul (hp m)).intervalIntegrable_of_Icc hS.1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (fun i _ => (hp i).intervalIntegrable_of_Icc hS.1)] at hid
  have hb : 0 ≤ ∫ s in (0 : ℝ)..S, signedProduction (Z s) m :=
    intervalIntegral.integral_nonneg hS.1 (fun s hs => mul_nonneg (neg_nonneg.mpr (hm s hs)) (sq_nonneg _))
  have hb' := mul_nonneg (show 0 ≤ 2*μ by positivity) hb
  have hsum0 := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hprod i)
  rw [Finset.sum_add_distrib] at hsum0
  have hes := hearly.sum_le_tsum (Finset.range m) (fun i _ => hearly0 i)
  have hs0 := mul_le_mul_of_nonneg_left
    (show (∑ k ∈ Finset.range m, ∫ s in (0 : ℝ)..S, signedProduction (Z s) k) ≤
      (∑' k, early k)+C from hsum0.trans (add_le_add hes (hlate m)))
    (show 0 ≤ 2*(1-μ) by linarith)
  have hp0 : prefixSq m (Z 0) ≤ ‖Z 0‖^2 := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq (Z 0)).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  linarith only [hid,hb',hs0,hp0]

private lemma prefix_flux_lift_onClosed {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1,ht.2.trans_lt hS⟩).mono (fun _ hs => ⟨hs.1,hs.2.trans_lt hS⟩)

private lemma prefix_flux_lift_negative_cont {S : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (k : ℕ) :
    ContinuousOn (fun t => negPart (Z t) k) (Icc 0 S) := by
  unfold negPart
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  exact hmax.comp_continuousOn (((coord k).continuous.comp_continuousOn hZc).neg.prodMk
      continuousOn_const)


private lemma prefix_flux_lift_split {S a b : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a + (∫ t in a..b, negPart (Z t) k) = negExposure Z k b := by
  have hn := prefix_flux_lift_negative_cont hZc k
  have h₁ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume 0 a :=
    (hn.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume a b :=
    (hn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂


private lemma prefix_flux_before_hit_pos {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hHit : VariableExposureHit (fun _ => H) Z T (j+2) τ)
    {s : ℝ} (hs : s ∈ Ico 0 τ) : 0 < -(Z s (j+2)) := by
  by_contra! hnonneg
  have hD := prefix_flux_lift_onClosed hZ hHit.1.2
  have hZc : ContinuousOn Z (Icc 0 τ) := fun t ht => (hD t ht).continuousWithinAt
  have hzero : (∫ t in s..τ, negPart (Z t) (j+2)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2.le] at ht
    have hsub := Icc_subset_Icc hs.1 ht.2
    have he := ahead_le hμ ht.1 (fun u hu => (hD u (hsub hu)).mono hsub) j
    exact max_eq_right (he.trans (mul_nonpos_of_nonpos_of_nonneg hnonneg (Real.exp_pos _).le))
  have h := prefix_flux_lift_split hZc hs.1 hs.2.le le_rfl (j+2)
  rw [hzero,add_zero,hHit.2.1] at h
  exact (hHit.2.2 s hs).ne h

private lemma prefix_flux_through_hit_nonneg {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hH : 0 < H)
    (hHit : VariableExposureHit (fun _ => H) Z T (j+2) τ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    0 ≤ -(Z s (j+2)) := by
  rcases hs.2.lt_or_eq with hlt | he
  · exact (prefix_flux_before_hit_pos hμ hZ hHit ⟨hs.1,hlt⟩).le
  subst s
  have hτ : 0 < τ := by
    have hτ0 := hHit.1.1
    by_contra! hh
    have hτ' := hτ0.antisymm hh
    have heq := hHit.2.1
    rw [← hτ'] at heq
    simp [negExposure] at heq
    linarith
  have hc : ContinuousOn (fun t => -(Z t (j+2))) (Icc 0 τ) :=
    (((coord (j+2)).continuous.comp_continuousOn fun t ht =>
      (prefix_flux_lift_onClosed hZ hHit.1.2 t ht).continuousWithinAt).neg)
  have hmem : τ ∈ closure (Ico 0 τ) := by
    rw [closure_Ico hτ.ne]; exact right_mem_Icc.mpr hτ.le
  exact ContinuousWithinAt.closure_le (f := fun _ => 0) (g := fun t => -(Z t (j+2))) hmem
    continuousWithinAt_const ((hc τ hs).mono Ico_subset_Icc_self)
    (fun t ht => (prefix_flux_before_hit_pos hμ hZ hHit ht).le)


/-- Internal positive production after each variable first hit is the only
uncontrolled term. Low shells are included as wholly late (cutoff at zero). -/
theorem critical_norm_sq_le_late_variableHits {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {S : ℝ} (hS : S ∈ Ico 0 T)
    (H : ℕ → ℝ) (hmono : Monotone H)
    (hw : Summable (fun i : ℕ => (Real.exp (H (i-1))*Z 0 i)^2))
    {N : ℕ} (hN : 2 ≤ N) (τ : ℕ → ℝ)
    (hpos : ∀ i, 0 < H (N+i))
    (hτ : ∀ i, VariableExposureHit H Z T (N+i) (τ i))
    (htend : Filter.Tendsto τ Filter.atTop (𝓝 T)) {C : ℝ}
    (hlate : ∀ m, (∑ k ∈ Finset.range m,
      ∫ s in min S (if N ≤ k then τ (k-N) else 0)..S, positiveProduction (Z s) k) ≤ C) :
    ‖Z S‖^2 ≤ ‖Z 0‖^2 + 2*(1-μ)*(C +
      ((1-μ)⁻¹ * ∑' i : ℕ, (Real.exp (H (N+i))*Z 0 (N+i+1))^2)/2) := by
  let D := fun i => frozenTailEnergy μ (N+i+1) (Z (τ i)) -
      frozenTailEnergy μ (N+i+1) (Z 0)
  obtain ⟨hD0,hDS,hDB⟩ := variableExposureHits_preactivation_flux hμ0 hμ1 hZ H hmono hw hN τ hpos hτ
  change (∀ i, 0 ≤ D i) at hD0
  change Summable D at hDS
  change (∑' i, D i) ≤ _ at hDB
  let σ := fun k => if N ≤ k then τ (k-N) else 0
  let early := fun k => if N ≤ k then D (k-N)/2 else 0
  have hσ0 (k : ℕ) : 0 ≤ σ k := by
    by_cases hk : N ≤ k
    · simpa only [σ, if_pos hk] using (hτ (k-N)).1.1
    · simp [σ, hk]
  have he0 (k : ℕ) : 0 ≤ early k := by
    by_cases hk : N ≤ k
    · simpa only [early, if_pos hk] using div_nonneg (hD0 (k-N)) (by norm_num : (0 : ℝ) ≤ 2)
    · simp [early, hk]
  have he_eq (i : ℕ) : early (i+N) = D i/2 := by
    simp [early]
  have heS : Summable early := by
    apply (summable_nat_add_iff N).1
    simpa only [he_eq] using hDS.div_const 2
  have he_sum : (∑' k, early k) = (∑' i, D i)/2 := by
    have hpre : (∑ k ∈ Finset.range N, early k) = 0 :=
      Finset.sum_eq_zero (fun k hk => by simp [early, (Finset.mem_range.mp hk).not_ge])
    have hh := heS.sum_add_tsum_nat_add N
    rw [hpre, zero_add] at hh
    rw [← hh]
    simp only [he_eq, div_eq_mul_inv, tsum_mul_right]
  have hsign (k : ℕ) (hk : N ≤ k) {s : ℝ} (hs : s ∈ Icc 0 (τ (k-N))) :
      Z s k ≤ 0 := by
    let j := k-2
    have hj : j+2 = k := by dsimp [j]; omega
    have he : N+(k-N)=k := Nat.add_sub_of_le hk
    have hhit : VariableExposureHit (fun _ => H k) Z T (j+2) (τ (k-N)) := by
      rw [hj, ← he]
      simpa only [he] using hτ (k-N)
    have hh := prefix_flux_through_hit_nonneg hμ0 hZ (by simpa only [he] using hpos (k-N)) hhit hs
    rw [hj] at hh
    exact neg_nonneg.mp hh
  have he_cap (k : ℕ) : (∫ s in 0..min S (σ k), positiveProduction (Z s) k) ≤ early k := by
    by_cases hk : N ≤ k
    · let t := τ (k-N)
      have ht := (hτ (k-N)).1
      have he : N+(k-N)=k := Nat.add_sub_of_le hk
      have hD' : D (k-N) = ∫ s in 0..t, 2*positiveProduction (Z s) k := by
        dsimp [D,t]
        rw [he, frozenTailEnergy_sub_eq_integral hμ0 hμ1.le hZ le_rfl ht.1 ht.2]
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        simp only [positiveProduction, negPart, max_eq_left (neg_nonneg.mpr (hsign k hk hs))]
        ring
      rw [intervalIntegral.integral_const_mul] at hD'
      simp only [early, σ, if_pos hk]
      change (∫ s in 0..min S t, positiveProduction (Z s) k) ≤ D (k-N)/2
      rw [hD']
      have hc : ContinuousOn Z (Icc 0 t) :=
        fun s hs => (prefix_flux_lift_onClosed hZ ht.2 s hs).continuousWithinAt
      have hn := prefix_flux_lift_negative_cont hc k
      have hp : ContinuousOn (fun s => positiveProduction (Z s) k) (Icc 0 t) :=
        hn.mul (((coord (k+1)).continuous.comp_continuousOn hc).pow 2)
      have hb0 : 0 ≤ min S t := le_min hS.1 ht.1
      have hb : min S t ≤ t := min_le_right _ _
      have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hp.mono (Icc_subset_Icc_right hb)).intervalIntegrable_of_Icc hb0)
        ((hp.mono (Icc_subset_Icc_left hb0)).intervalIntegrable_of_Icc hb)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hb (fun s _ =>
        mul_nonneg (show 0 ≤ negPart (Z s) k from le_max_right _ _) (sq_nonneg (Z s (k+1))))
      change 0 ≤ (∫ s in min S t..t, positiveProduction (Z s) k) at hnn
      linarith only [hs,hnn]
    · simp [early, σ, hk, min_eq_right hS.1]
  have hnear : ∀ᶠ m : ℕ in Filter.atTop, ∀ s ∈ Icc 0 S, Z s m ≤ 0 := by
    have hgt := htend.eventually (eventually_gt_nhds hS.2)
    obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hgt
    filter_upwards [Filter.eventually_ge_atTop (N+i)] with m hm
    have hmN : N ≤ m := by omega
    intro s hs
    exact hsign m hmN ⟨hs.1,hs.2.trans (hi (m-N) (by omega)).le⟩
  have h := critical_norm_sq_le_late_production hμ0 hμ1.le hZ hS σ hσ0 heS he0 he_cap hnear hlate
  rw [he_sum] at h
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) _)
  linarith only [hDB]
end Obukhov
