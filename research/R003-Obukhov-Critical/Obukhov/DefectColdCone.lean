import Obukhov.MacroscopicFrontUpper

open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

/-- Weighted physical energy at and above shell j. -/
def defectSuffix (μ : ℝ) (Z : ℝ → L2) (j : ℕ) (t : ℝ) : ℝ :=
  μ^j*frozenTailEnergy μ j (Z t)

theorem defectSuffix_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (Z : ℝ → L2) (j : ℕ) (t : ℝ) :
    0 ≤ defectSuffix μ Z j t :=
  mul_nonneg (pow_nonneg hμ _) (tsum_nonneg fun _ => by positivity)

private lemma defectSuffix_le_energy {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {t : ℝ} (ht : t ∈ Ico 0 T)
    (j : ℕ) : defectSuffix μ Z j t ≤ ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 := by
  unfold defectSuffix
  rw [frozenTailEnergy_physical_remainder hμ0 hμ1,
    terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ ht]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity)

/-- Global square-form seed for a positive-defect suffix. -/
theorem exists_defectSuffix_sq_seed {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hD : 0 < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ j t, t ∈ Ico 0 T →
      (T-t)*(defectSuffix μ Z j t)^2 ≤ C*(Real.sqrt μ)^j := by
  let r := Real.sqrt μ
  let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let D := M^2-‖W‖^2
  change 0 < D at hD
  have hr : 0 < r := Real.sqrt_pos.mpr hμ0
  have hr1 : r < 1 := by dsimp [r]; simpa using (Real.sqrt_lt_sqrt hμ0.le hμ1)
  have hDM : D ≤ M^2 := sub_le_self _ (sq_nonneg _)
  let a := Real.sqrt ((1+r)/2)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have haeq : a^2 = (1+r)/2 := Real.sq_sqrt (by positivity)
  have har : r < a^2 := by rw [haeq]; linarith
  have ha1 : a^2 < 1 := by rw [haeq]; linarith
  let K := 2*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹
  have hK : 0 ≤ K := by
    have hA : 0 < 1-a^2 := sub_pos.mpr ha1
    have hB : 0 < 1-r/a^2 := sub_pos.mpr ((div_lt_one (sq_pos_of_pos ha0)).2 har)
    dsimp [K,M]
    positivity
  let C := max (K/r*(M^2/D)^2) (T*M^4/r^2)+1
  have hC0 : 0 < C := by
    have hh : 0 ≤ T*M^4/r^2 := by positivity
    dsimp [C]
    linarith [le_max_right (K/r*(M^2/D)^2) (T*M^4/r^2)]
  refine ⟨C,hC0,fun j t ht => ?_⟩
  have htR := sub_pos.mpr ht.2
  let B := defectSuffix μ Z j t
  have hB0 : 0 ≤ B := defectSuffix_nonneg hμ0.le Z j t
  have hBM : B ≤ M^2 := defectSuffix_le_energy hμ0.le hμ1.le hZ ht j
  change (T-t)*B^2 ≤ C*r^j
  by_cases hj : 3 ≤ j
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k+3 := ⟨j-3, by omega⟩
    let L := min B D
    have hL0 : 0 ≤ L := le_min hB0 hD.le
    have hLM : L ≤ D := min_le_right _ _
    have hLB : L ≤ B := min_le_left _ _
    have hraw := physical_defect_remaining_time_upper hμ0 hμ1 hT hZ hW hL0 hLM ht k hLB ha0 har ha1
    change r*(T-t)*L^2 ≤ 2*r^(k+3)*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹ at hraw
    have hraw' : (T-t)*L^2 ≤ (K/r)*r^(k+3) := by
      apply le_of_mul_le_mul_left _ hr
      calc
        _ = r*(T-t)*L^2 := by ring
        _ ≤ _ := hraw
        _ = _ := by dsimp [K]; field_simp
    have hBL : B ≤ L*(M^2/D) := by
      have hquot : 1 ≤ M^2/D := (le_div_iff₀ hD).2 (by simpa using hDM)
      by_cases h : B ≤ D
      · dsimp [L]
        rw [min_eq_left h]
        simpa using mul_le_mul_of_nonneg_left hquot hB0
      · dsimp [L]
        rw [min_eq_right (le_of_not_ge h)]
        convert hBM using 1
        field_simp
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hBL 2) htR.le
    rw [mul_pow, ←mul_assoc] at hh
    calc
      _ ≤ _ := hh
      _ ≤ ((K/r)*r^(k+3))*(M^2/D)^2 :=
        mul_le_mul_of_nonneg_right hraw' (sq_nonneg _)
      _ = (K/r*(M^2/D)^2)*r^(k+3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_left (K/r*(M^2/D)^2) (T*M^4/r^2)])
        (pow_nonneg hr.le _)
  · have hj2 : j ≤ 2 := by omega
    have hpow : r^2 ≤ r^j := pow_le_pow_of_le_one hr.le hr1.le hj2
    have hT0 : 0 ≤ T := hT.le
    have hbound : (T-t)*B^2 ≤ T*M^4 := by
      have hpow := pow_le_pow_left₀ hB0 hBM 2
      calc
        _ ≤ T*(M^2)^2 := mul_le_mul (by linarith [ht.1]) hpow (sq_nonneg _) hT0
        _ = _ := by ring
    calc
      _ ≤ _ := hbound
      _ = (T*M^4/r^2)*r^2 := by field_simp
      _ ≤ (T*M^4/r^2)*r^j := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith [le_max_right (K/r*(M^2/D)^2) (T*M^4/r^2)]) (pow_nonneg hr.le _)


/-- A suffix below the defect at a proper time certifies that its left
boundary has been strictly negative at all earlier proper times. -/
theorem strictly_negative_before_of_defectSuffix_lt {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : t ∈ Ico 0 T)
    (hcold : defectSuffix μ Z (j+1) t <
      ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 - ‖W‖^2)
    {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) : Z u j < 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k+2 := ⟨j-2,by omega⟩
  have hp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
      (h : 0 ≤ Z a (k+2)) : 0 ≤ Z b (k+2) := by
    have hd (s : ℝ) (hs : s ∈ Icc a b) :=
      (hZ s ⟨ha.trans hs.1,hs.2.trans_lt hb⟩).mono
        (show Icc a b ⊆ Ico 0 T from fun _ hv => ⟨ha.trans hv.1,hv.2.trans_lt hb⟩)
    exact neg_nonpos.mp ((ahead_le hμ0.le hab hd k).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (Real.exp_nonneg _)))
  by_contra! hbad
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hmem : ∀ᶠ s in 𝓝[Ico 0 T] T, s ∈ Ico t T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ← nhdsWithin_Ico_eq_nhdsLT ht.2]
    exact eventually_mem_nhdsWithin
  have hL := terminal_physical_tail_limit hμ0.le hμ1 hZ hW (k+2)
  have hQ : (∑ j ∈ Finset.range (k+3), (W j)^2) ≤ ‖W‖^2 := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq W).sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hcomp : ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 -
      (∑ j ∈ Finset.range (k+3), (W j)^2) ≤ defectSuffix μ Z (k+3) t := by
    apply le_of_tendsto hL
    apply hmem.mono
    intro s hs
    have hflux := physical_suffix_flux_identity hμ0.le hμ1 hZ ht.1 hs.1 hs.2 (k+2)
    have hi : 0 ≤ ∫ v in t..s, -(2*(-Z v (k+2))*((Real.sqrt μ)^(k+3)*Z v (k+3))^2) :=
      intervalIntegral.integral_nonneg hs.1 (fun v hv => neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (neg_nonpos.mpr (hp hu (hut.trans hv.1) (hv.2.trans_lt hs.2) hbad)))
          (sq_nonneg _)))
    rw [intervalIntegral.integral_neg] at hi
    unfold defectSuffix
    linarith only [hflux,hi]
  linarith only [hcomp,hcold,hQ]

/-- One fixed small energy-cone threshold certifies all high signs up through
the midpoint between a proper time u and the terminal time T. -/
theorem exists_defect_cold_cone {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hD : 0 < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k, 2 ≤ k → ∀ u ∈ Ico 0 T,
      (Real.sqrt μ)^k ≤ ε*(T-u) →
      ∀ j, k ≤ j → ∀ s ∈ Icc 0 ((u+T)/2), Z s j < 0 := by
  obtain ⟨C,hC,hbound⟩ := exists_defectSuffix_sq_seed hμ0 hμ1 hT hZ hW hD
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2
  let ε := D^2/(4*C)
  have hD' : 0 < D := hD
  refine ⟨ε,by dsimp [ε]; positivity,fun k hk u hu hcone j hj s hs => ?_⟩
  let v := (u+T)/2
  have hv : v ∈ Ico 0 T := ⟨by dsimp [v]; linarith [hu.1],by dsimp [v]; linarith [hu.2]⟩
  have hr : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg _
  have hr1 : Real.sqrt μ ≤ 1 := by simpa using Real.sqrt_le_sqrt hμ1.le
  have hgeom := pow_le_pow_of_le_one hr hr1 (show k ≤ j+1 by omega)
  have hR : 0 < T-v := sub_pos.mpr hv.2
  have hraw := (hbound (j+1) v hv).trans (mul_le_mul_of_nonneg_left (hgeom.trans hcone) hC.le)
  have hscale : C*(ε*(T-u)) = (T-v)*(D^2/2) := by
    dsimp [ε,v]
    field_simp
    ring
  rw [hscale] at hraw
  have hsq := le_of_mul_le_mul_left hraw hR
  have hlt : defectSuffix μ Z (j+1) v < D := by
    by_contra! hh
    have hp := pow_le_pow_left₀ hD'.le hh 2
    linarith only [hsq,hp,sq_pos_of_pos hD']
  exact strictly_negative_before_of_defectSuffix_lt hμ0 hμ1.le hT hZ hW
    (hk.trans hj) hv hlt hs.1 hs.2

/-- Equivalently, the physical suffix has the global square-root seed. -/
theorem exists_defectSuffix_sqrt_seed {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hD : 0 < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ j t, t ∈ Ico 0 T →
      defectSuffix μ Z j t ≤ C * Real.sqrt ((Real.sqrt μ)^j/(T-t)) := by
  obtain ⟨C,hC,hs⟩ := exists_defectSuffix_sq_seed hμ0 hμ1 hT hZ hW hD
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,fun j t ht => ?_⟩
  apply le_of_sq_le_sq' (by positivity)
  rw [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (by have := sub_nonneg.mpr ht.2.le; positivity),
    ← mul_div_assoc]
  apply (le_div_iff₀ (sub_pos.mpr ht.2)).mpr
  rw [mul_comm]
  exact hs j t ht

end Obukhov
