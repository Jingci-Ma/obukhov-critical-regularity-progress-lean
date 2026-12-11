import Obukhov.TwoSidedAgeObstruction

open Set Filter MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

private theorem shell_change_eq_integral {μ T a b : ℝ}
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (j : ℕ) :
    Z b (j+1)-Z a (j+1) =
      ∫ t in a..b, μ*(Z t (j+2))^2 - Z t j*Z t (j+1) := by
  have hD (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
    (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)
  have hc : ContinuousOn Z (Icc a b) := fun t ht => (hD t ht).continuousWithinAt
  have hcc (k : ℕ) : ContinuousOn (fun t => Z t k) (Icc a b) :=
    (coord k).continuous.comp_continuousOn hc
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hcc (j+1))
    (fun t ht => by
      have hh := (hasDerivWithinAt_coord (hD t (Ioo_subset_Icc_self ht)) (j+1)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      simpa only [F_apply,prev_succ] using hh)
    (((continuousOn_const.mul ((hcc (j+2)).pow 2)).sub
      ((hcc j).mul (hcc (j+1)))).intervalIntegrable_of_Icc hab)).symm

private theorem coordinate_pos_persists_on_proper {μ T a b : ℝ}
    (hμ : 0 ≤ μ) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ)
    (hza : 0 ≤ Z a (k+2)) : 0 ≤ Z b (k+2) := by
  have hD (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
    (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)
  have hh := ahead_le hμ hab hD k
  exact neg_nonpos.mp (hh.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hza) (Real.exp_nonneg _)))

private theorem coordinate_strict_pos_persists_on_proper {μ T a b : ℝ}
    (hμ : 0 ≤ μ) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ)
    (hza : 0 < Z a (k+2)) : 0 < Z b (k+2) := by
  have hD (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
    (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)
  have hh := ahead_le hμ hab hD k
  exact neg_neg_iff_pos.mp (hh.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hza) (Real.exp_pos _)))

/-- At a negative-to-positive zero of shell k+3, the predecessor's sign
decides which lobe must have been fed by time-integrated successor
square. Thus large exposures in both lobes require large successor
quadratic pressure on at least one side of the flip. -/
theorem flip_lobe_successor_pressure {μ T a b σ : ℝ}
    (hμ : 0 ≤ μ) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (haσ : a ≤ σ) (hσb : σ ≤ b) (hb : b < T) (k : ℕ)
    (hz : Z σ (k+3) = 0)
    (hneg : ∀ t ∈ Icc a σ, Z t (k+3) ≤ 0) :
    ((∫ t in a..σ, negPart (Z t) (k+3)) ≤
      μ*(σ-a)*(∫ t in a..σ, (Z t (k+4))^2)) ∨
    ((∫ t in σ..b, shellPos (Z t) (k+3)) ≤
      μ*(b-σ)*(∫ t in σ..b, (Z t (k+4))^2)) := by
  have hab := haσ.trans hσb
  have hc : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)).continuousWithinAt
  have hcc (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc a b) :=
    (coord j).continuous.comp_continuousOn hc
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hnC : ContinuousOn (fun t => negPart (Z t) (k+3)) (Icc a b) :=
    hm.comp_continuousOn (((hcc (k+3)).neg).prodMk continuousOn_const)
  have hprod : ContinuousOn (fun t => μ*(Z t (k+4))^2-Z t (k+2)*Z t (k+3)) (Icc a b) :=
    (continuousOn_const.mul ((hcc (k+4)).pow 2)).sub ((hcc (k+2)).mul (hcc (k+3)))
  have hsq : ContinuousOn (fun t => (Z t (k+4))^2) (Icc a b) := (hcc _).pow 2
  by_cases hσ : Z σ (k+2) ≤ 0
  · left
    let G := μ*(∫ t in a..σ, (Z t (k+4))^2)
    have hpoint (t : ℝ) (ht : t ∈ Icc a σ) : negPart (Z t) (k+3) ≤ G := by
      have hh := shell_change_eq_integral hZ (ha.trans ht.1) ht.2 (hσb.trans_lt hb) (k+2)
      rw [hz,zero_sub] at hh
      have hsub : Icc t σ ⊆ Icc a b := Icc_subset_Icc ht.1 hσb
      have hle := intervalIntegral.integral_mono_on (μ := volume) ht.2
        ((hprod.mono hsub).intervalIntegrable_of_Icc ht.2)
        (((continuousOn_const.mul (hsq.mono hsub))).intervalIntegrable_of_Icc ht.2)
        (fun w hw => by
          have hsite : Z w (k+2) ≤ 0 := by
            by_contra! he
            exact (not_lt_of_ge hσ) (coordinate_strict_pos_persists_on_proper hμ hZ
              (ha.trans (ht.1.trans hw.1)) hw.2 (hσb.trans_lt hb) k he)
          exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos hsite
            (hneg w ⟨ht.1.trans hw.1,hw.2⟩)))
      rw [intervalIntegral.integral_const_mul] at hle
      have hle2 := intervalIntegral.integral_mono_interval (μ := volume) ht.1 ht.2 le_rfl
        (Eventually.of_forall (fun t => sq_nonneg (Z t (k+4))))
        ((hsq.mono (Icc_subset_Icc_right hσb)).intervalIntegrable_of_Icc haσ)
      unfold negPart
      rw [max_eq_left (neg_nonneg.mpr (hneg t ht))]
      exact hh.trans_le (hle.trans (mul_le_mul_of_nonneg_left hle2 hμ))
    have hh := intervalIntegral.integral_mono_on (μ := volume) haσ
      ((hnC.mono (Icc_subset_Icc_right hσb)).intervalIntegrable_of_Icc haσ)
      (continuous_const.intervalIntegrable a σ : IntervalIntegrable (fun _ => G) volume a σ) hpoint
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    exact hh.trans_eq (by dsimp [G]; ring)
  · right
    let G := μ*(∫ t in σ..b, (Z t (k+4))^2)
    have hpoint (t : ℝ) (ht : t ∈ Icc σ b) : shellPos (Z t) (k+3) ≤ G := by
      have hh := shell_change_eq_integral hZ (ha.trans haσ) ht.1 (ht.2.trans_lt hb) (k+2)
      rw [hz,sub_zero] at hh
      have hsub : Icc σ t ⊆ Icc a b := Icc_subset_Icc haσ ht.2
      have hle := intervalIntegral.integral_mono_on (μ := volume) ht.1
        ((hprod.mono hsub).intervalIntegrable_of_Icc ht.1)
        (((continuousOn_const.mul (hsq.mono hsub))).intervalIntegrable_of_Icc ht.1)
        (fun w hw => by
          have hprev := coordinate_pos_persists_on_proper hμ hZ (ha.trans haσ) hw.1
            (hw.2.trans_lt (ht.2.trans_lt hb)) k (le_of_not_ge hσ)
          have hwpos := coordinate_pos_persists_on_proper hμ hZ (ha.trans haσ) hw.1
            (hw.2.trans_lt (ht.2.trans_lt hb)) (k+1) (by simp only [Nat.add_assoc,hz,le_refl])
          exact sub_le_self _ (mul_nonneg hprev hwpos))
      rw [intervalIntegral.integral_const_mul] at hle
      have hle2 := intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
        (Eventually.of_forall (fun t => sq_nonneg (Z t (k+4))))
        ((hsq.mono (Icc_subset_Icc_left haσ)).intervalIntegrable_of_Icc hσb)
      unfold shellPos
      have htpos := coordinate_pos_persists_on_proper hμ hZ (ha.trans haσ) ht.1
        (ht.2.trans_lt hb) (k+1) (by simp only [Nat.add_assoc,hz,le_refl])
      rw [max_eq_left htpos]
      exact hh.trans_le (hle.trans (mul_le_mul_of_nonneg_left hle2 hμ))
    have hh := intervalIntegral.integral_mono_on (μ := volume) hσb
      (((continuousOn_shellPos hc (k+3)).mono (Icc_subset_Icc_left haσ)).intervalIntegrable_of_Icc hσb)
      (continuous_const.intervalIntegrable σ b : IntervalIntegrable (fun _ => G) volume σ b) hpoint
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    exact hh.trans_eq (by dsimp [G]; ring)


private theorem exists_sign_of_integral_pos {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {f : ℝ → ℝ} (hI : K < ∫ t in a..b, max (f t) 0) :
    ∃ t ∈ Icc a b, 0 < f t := by
  by_contra! hh
  have hz : (∫ t in a..b, max (f t) 0) = 0 := by
    calc
      _ = ∫ t in a..b, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab] at ht
        exact max_eq_right (hh t ht)
      _ = _ := intervalIntegral.integral_zero
  linarith only [hK,hI,hz]

/-- At a zero of the active shell, on at least one of its two sign lobes
the entire weighted suffix at the zero dominates that shell's squared
amplitude throughout the lobe. In particular a large lobe forces an
instantaneously large weighted ahead tail, not just integrated pressure. -/
theorem flip_lobe_forces_ahead_tail {μ T a b σ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (haσ : a ≤ σ) (hσb : σ ≤ b) (hb : b < T) (k : ℕ)
    (hz : Z σ (k+3) = 0) :
    let A := μ*frozenTailEnergy μ (k+4) (Z σ)
    ((∫ t in a..σ, negPart (Z t) (k+3)) ≤ (σ-a)*Real.sqrt A) ∨
    ((∫ t in σ..b, shellPos (Z t) (k+3)) ≤ (b-σ)*Real.sqrt A) := by
  intro A
  have hab := haσ.trans hσb
  have hc : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)).continuousWithinAt
  have hcc (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc a b) :=
    (coord j).continuous.comp_continuousOn hc
  have hsum : Summable (fun n : ℕ => μ^n*(Z σ (k+3+n))^2) := by
    have hs : Summable (fun n : ℕ => (Z σ (k+3+n))^2) := by
      simpa only [Nat.add_comm (k+3)] using (summable_nat_add_iff (k+3)).2 (summable_sq (Z σ))
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))
      (fun n => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hμ.le hμ1)) hs
  have hA : frozenTailEnergy μ (k+3) (Z σ) = A := by
    unfold A frozenTailEnergy
    rw [hsum.tsum_eq_zero_add,show k+3+0 = k+3 by omega,hz]
    simp only [pow_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    rw [← tsum_mul_left]
    congr 1
    funext n
    rw [pow_succ,show k+3+(n+1)=k+4+n by omega]
    ring
  have hA0 : 0 ≤ A := mul_nonneg hμ.le (tsum_nonneg fun n => by positivity)
  have hcoord (t : ℝ) (ht : frozenTailEnergy μ (k+3) (Z t) ≤ A) :
      |Z t (k+3)| ≤ Real.sqrt A := by
    have hh := defectShell_sq_le_tail hμ.le hμ1 Z t (k+3)
    unfold defectShell defectTail at hh
    rw [neg_mul,neg_sq,mul_pow,←pow_mul,Nat.mul_comm (k+3) 2,pow_mul,Real.sq_sqrt hμ.le] at hh
    have he := (le_of_mul_le_mul_left hh (pow_pos hμ _)).trans ht
    exact (Real.le_sqrt (abs_nonneg _) hA0).2 (by simpa only [sq_abs] using he)
  by_cases hσ : Z σ (k+2) ≤ 0
  · left
    have hnegC : ContinuousOn (fun t => negPart (Z t) (k+3)) (Icc a b) := by
      have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
      exact hm.comp_continuousOn (((hcc (k+3)).neg).prodMk continuousOn_const)
    have hf (t : ℝ) (ht : t ∈ Icc a σ) : negPart (Z t) (k+3) ≤ Real.sqrt A := by
      have hh := frozenTailEnergy_sub_eq_integral hμ.le hμ1 hZ
        (ha.trans ht.1) ht.2 (hσb.trans_lt hb) (k+2)
      rw [hA] at hh
      have hnon : 0 ≤ ∫ s in t..σ, -2*(Z s (k+2)*(Z s (k+3))^2) :=
        intervalIntegral.integral_nonneg ht.2 (fun s hs => by
          have hn : Z s (k+2) ≤ 0 := by
            by_contra! he
            exact (not_lt_of_ge hσ) (coordinate_strict_pos_persists_on_proper hμ.le hZ
              (ha.trans (ht.1.trans hs.1)) hs.2 (hσb.trans_lt hb) k he)
          exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)))
      exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hcoord t (by linarith only [hh,hnon]))
    have hi := intervalIntegral.integral_mono_on (μ := volume) haσ
      ((hnegC.mono (Icc_subset_Icc_right hσb)).intervalIntegrable_of_Icc haσ)
      (continuous_const.intervalIntegrable a σ : IntervalIntegrable (fun _ => Real.sqrt A) volume a σ) hf
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hi
  · right
    have hf (t : ℝ) (ht : t ∈ Icc σ b) : shellPos (Z t) (k+3) ≤ Real.sqrt A := by
      have hh := frozenTailEnergy_sub_eq_integral hμ.le hμ1 hZ
        (ha.trans haσ) ht.1 (ht.2.trans_lt hb) (k+2)
      rw [hA] at hh
      have hnon : 0 ≤ ∫ s in σ..t, -(-2*(Z s (k+2)*(Z s (k+3))^2)) :=
        intervalIntegral.integral_nonneg ht.1 (fun s hs => by
          have hp := coordinate_pos_persists_on_proper hμ.le hZ (ha.trans haσ) hs.1
            (hs.2.trans_lt (ht.2.trans_lt hb)) k (le_of_not_ge hσ)
          exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
            (mul_nonneg hp (sq_nonneg _))))
      rw [intervalIntegral.integral_neg] at hnon
      exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hcoord t (by linarith only [hh,hnon]))
    have hi := intervalIntegral.integral_mono_on (μ := volume) hσb
      (((continuousOn_shellPos hc (k+3)).mono (Icc_subset_Icc_left haσ)).intervalIntegrable_of_Icc hσb)
      (continuous_const.intervalIntegrable σ b : IntervalIntegrable (fun _ => Real.sqrt A) volume σ b) hf
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hi

set_option maxHeartbeats 2000000 in
/-- Every nonextendible trajectory has arbitrarily distant flips with
large negative and positive lobes. On the very same window the
next shell must also carry large age-normalized quadratic pressure,
not merely a large instantaneous amplitude. -/
theorem nonextendible_remote_flip_pressure_and_ahead {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ u ∈ Ico s T, ∃ j ≥ N,
      let a := max s (2*u-T)
      let b := (u+T)/2
      Z s j < 0 ∧
      K < (∫ t in a..u, negPart (Z t) j) ∧
      K < (∫ t in u..b, shellPos (Z t) j) ∧
      K < μ*(b-a)*(∫ t in a..b, (Z t (j+1))^2) ∧
      ∃ σ ∈ Icc a b, Z σ j = 0 ∧
        K < (b-a)*Real.sqrt (μ*frozenTailEnergy μ (j+1) (Z σ)) := by
  obtain ⟨u,hu,j,hj,hjneg,hneg,hpos⟩ :=
    nonextendible_remote_same_shell_two_sided_exposure hμ hμ1 hs hZ hNo (max N 3) K
  let a := max s (2*u-T)
  let b := (u+T)/2
  let k := j-3
  have hj3 : 3 ≤ j := (le_max_right _ _).trans hj
  have hk : k+3 = j := by dsimp [k]; omega
  have hk4 : k+4 = j+1 := by omega
  have hau : a ≤ u := max_le hu.1 (by linarith only [hu.2])
  have hub : u ≤ b := by dsimp [b]; linarith only [hu.2]
  have hab := hau.trans hub
  have ha : 0 ≤ a := hs.1.trans (le_max_left _ _)
  have hb : b < T := by dsimp [b]; linarith only [hu.2]
  have hc : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ hv => ⟨ha.trans hv.1,hv.2.trans_lt hb⟩)).continuousWithinAt
  have hcc (l : ℕ) : ContinuousOn (fun t => Z t l) (Icc a b) :=
    (coord l).continuous.comp_continuousOn hc
  obtain ⟨c,hcI,hcneg⟩ := exists_sign_of_integral_pos (f := fun t => -Z t j) hau hK hneg
  obtain ⟨d,hdI,hdpos⟩ := exists_sign_of_integral_pos (f := fun t => Z t j) hub hK hpos
  have hza : Z a j < 0 := by
    by_contra! hh
    have hf := coordinate_pos_persists_on_proper hμ.le hZ ha hcI.1
      (hcI.2.trans_lt hu.2) (k+1) (by rwa [Nat.add_assoc,hk])
    rw [Nat.add_assoc,hk] at hf
    linarith only [hf,hcneg]
  have hzb : 0 < Z b j := by
    have hf := coordinate_strict_pos_persists_on_proper hμ.le hZ
      (ha.trans (hau.trans hdI.1)) hdI.2 hb (k+1) (by rwa [Nat.add_assoc,hk])
    rwa [Nat.add_assoc,hk] at hf
  let E := Icc a b ∩ (fun t => Z t j) ⁻¹' ({0} : Set ℝ)
  have hE0 : E.Nonempty := (intermediate_value_Icc hab (hcc j)) ⟨hza.le,hzb.le⟩
  have hEc : IsCompact E := isCompact_Icc.of_isClosed_subset
    ((hcc j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨σ,hσ,hmin⟩ := hEc.exists_isLeast hE0
  have hσzero : Z σ j = 0 := hσ.2
  have hn (t : ℝ) (ht : t ∈ Icc a σ) : Z t j ≤ 0 := by
    by_contra! htpos
    have hs : t < σ := lt_of_le_of_ne ht.2 (by intro he; rw [he,hσzero] at htpos; exact (lt_irrefl _ htpos))
    obtain ⟨v,hv,hv0⟩ := (intermediate_value_Icc ht.1
      ((hcc j).mono (Icc_subset_Icc_right (ht.2.trans hσ.1.2)))) ⟨hza.le,htpos.le⟩
    have hmem : v ∈ E := ⟨⟨hv.1,hv.2.trans (ht.2.trans hσ.1.2)⟩,hv0⟩
    exact (not_lt_of_ge (hmin hmem)) (hv.2.trans_lt hs)
  have hp (t : ℝ) (ht : t ∈ Icc σ b) : 0 ≤ Z t j := by
    have hh := coordinate_pos_persists_on_proper hμ.le hZ (ha.trans hσ.1.1)
      ht.1 (ht.2.trans_lt hb) (k+1) (by rw [Nat.add_assoc,hk,hσzero])
    rwa [Nat.add_assoc,hk] at hh
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hnc : ContinuousOn (fun t => negPart (Z t) j) (Icc a b) :=
    hm.comp_continuousOn (((hcc j).neg).prodMk continuousOn_const)
  have hpc := continuousOn_shellPos hc j
  have hposInt : (∫ t in u..b, shellPos (Z t) j) ≤ ∫ t in σ..b, shellPos (Z t) j := by
    rcases le_or_gt σ u with hh | hh
    · exact intervalIntegral.integral_mono_interval (μ := volume) hh hub le_rfl
        (Eventually.of_forall (fun _ => le_max_right _ _))
        ((hpc.mono (Icc_subset_Icc_left hσ.1.1)).intervalIntegrable_of_Icc hσ.1.2)
    · have hz : (∫ t in u..σ, shellPos (Z t) j) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hh.le] at ht
        exact max_eq_right (hn t ⟨hau.trans ht.1,ht.2⟩)
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) ((hpc.mono (Icc_subset_Icc hau hσ.1.2)).intervalIntegrable_of_Icc hh.le)
        ((hpc.mono (Icc_subset_Icc_left hσ.1.1)).intervalIntegrable_of_Icc hσ.1.2)
      rw [hz,zero_add] at hi
      exact hi.ge
  have hnegInt : (∫ t in a..u, negPart (Z t) j) ≤ ∫ t in a..σ, negPart (Z t) j := by
    rcases le_or_gt u σ with hh | hh
    · exact intervalIntegral.integral_mono_interval (μ := volume) le_rfl hau hh
        (Eventually.of_forall (fun _ => le_max_right _ _))
        ((hnc.mono (Icc_subset_Icc_right hσ.1.2)).intervalIntegrable_of_Icc hσ.1.1)
    · have hz : (∫ t in σ..u, negPart (Z t) j) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hh.le] at ht
        exact max_eq_right (neg_nonpos.mpr (hp t ⟨ht.1,ht.2.trans hub⟩))
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) ((hnc.mono (Icc_subset_Icc_right hσ.1.2)).intervalIntegrable_of_Icc hσ.1.1)
        ((hnc.mono (Icc_subset_Icc hσ.1.1 hub)).intervalIntegrable_of_Icc hh.le)
      rw [hz,add_zero] at hi
      exact hi.ge
  have hpr := flip_lobe_successor_pressure hμ.le hZ ha hσ.1.1 hσ.1.2 hb k
    (by rwa [hk]) (by simpa only [hk] using hn)
  rw [hk,hk4] at hpr
  have hsqI : IntervalIntegrable (fun t => (Z t (j+1))^2) volume a b :=
    ((hcc (j+1)).pow 2).intervalIntegrable_of_Icc hab
  have hAhead := flip_lobe_forces_ahead_tail hμ hμ1.le hZ ha hσ.1.1 hσ.1.2 hb k (by rwa [hk])
  rw [hk,hk4] at hAhead
  have hsA : 0 ≤ Real.sqrt (μ*frozenTailEnergy μ (j+1) (Z σ)) := Real.sqrt_nonneg _
  have hbound : K < (b-a)*Real.sqrt (μ*frozenTailEnergy μ (j+1) (Z σ)) := by
    rcases hAhead with h | h
    · exact hneg.trans_le (hnegInt.trans (h.trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hσ.1.2 _) hsA)))
    · exact hpos.trans_le (hposInt.trans (h.trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hσ.1.1 _) hsA)))
  refine ⟨u,hu,j,(le_max_left _ _).trans hj,hjneg,hneg,hpos,?_,σ,hσ.1,hσzero,hbound⟩
  rcases hpr with h|h
  · have hh := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hσ.1.1 hσ.1.2
      (Eventually.of_forall (fun _ => sq_nonneg (Z _ (j+1)))) hsqI
    have hlen : μ*(σ-a) ≤ μ*(b-a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hσ.1.2 _) hμ.le
    have hnon : 0 ≤ ∫ t in a..σ, (Z t (j+1))^2 :=
      intervalIntegral.integral_nonneg hσ.1.1 (fun _ _ => sq_nonneg _)
    exact hneg.trans_le (hnegInt.trans (h.trans (mul_le_mul hlen hh hnon (mul_nonneg hμ.le (sub_nonneg.mpr hab)))))
  · have hh := intervalIntegral.integral_mono_interval (μ := volume) hσ.1.1 hσ.1.2 le_rfl
      (Eventually.of_forall (fun _ => sq_nonneg (Z _ (j+1)))) hsqI
    have hlen : μ*(b-σ) ≤ μ*(b-a) := mul_le_mul_of_nonneg_left (sub_le_sub_left hσ.1.1 _) hμ.le
    have hnon : 0 ≤ ∫ t in σ..b, (Z t (j+1))^2 :=
      intervalIntegral.integral_nonneg hσ.1.2 (fun _ _ => sq_nonneg _)
    exact hpos.trans_le (hposInt.trans (h.trans (mul_le_mul hlen hh hnon (mul_nonneg hμ.le (sub_nonneg.mpr hab)))))




/-- The successor-pressure form without reporting the flip's instantaneous
ahead-tail bound. -/
theorem nonextendible_remote_flip_successor_pressure {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ u ∈ Ico s T, ∃ j ≥ N,
      let a := max s (2*u-T)
      let b := (u+T)/2
      Z s j < 0 ∧
      K < (∫ t in a..u, negPart (Z t) j) ∧
      K < (∫ t in u..b, shellPos (Z t) j) ∧
      K < μ*(b-a)*(∫ t in a..b, (Z t (j+1))^2) := by
  obtain ⟨u,hu,j,hj,hsj,hneg,hpos,hpressure,_⟩ :=
    nonextendible_remote_flip_pressure_and_ahead hμ hμ1 hs hZ hNo N K hK
  exact ⟨u,hu,j,hj,hsj,hneg,hpos,hpressure⟩

end Obukhov
