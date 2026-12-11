import Obukhov.AngularFrontWindow

open Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
noncomputable section
namespace Obukhov

private def excess (μ T : ℝ) (Z : ℝ → L2) (j : ℕ) (l u : ℝ) : ℝ :=
  ∫ t in l..u, effectiveSuffixDose μ Z j t - 1/(T-t)

private def gap (T l u : ℝ) := Real.log (T-l)-Real.log (T-u)

private theorem gap_nonneg {T l u : ℝ} (hlu : l ≤ u) (hu : u < T) :
    0 ≤ gap T l u :=
  sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr hu) (sub_le_sub_left hlu T))

private theorem gap_le {T l u a b : ℝ} (hal : a ≤ l) (hub : u ≤ b)
    (hlu : l ≤ u) (hb : b < T) : gap T l u ≤ gap T a b := by
  have hl := Real.log_le_log (sub_pos.mpr ((hlu.trans hub).trans_lt hb))
    (sub_le_sub_left hal T)
  have hu := Real.log_le_log (sub_pos.mpr hb) (sub_le_sub_left hub T)
  unfold gap
  linarith only [hl,hu]

/-- Average effective delivery finds a large age-normalized driver in
the same compact interval, without any angular hypothesis. -/
theorem effective_excess_finds_hot_driver {μ T l u L d : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u < T) (j : ℕ) (hd : 0 < d)
    (hband : ∀ t ∈ Icc l u, d ≤ properConeTail μ T Z t (j+1))
    (hdebt : L*(Real.log (T-l)-Real.log (T-u)) <
      ∫ t in l..u, effectiveSuffixDose μ Z j t - 1/(T-t)) :
    ∃ t ∈ Icc l u, L < (T-t)*|Z t j| := by
  by_contra! hcap
  have hEc (t : ℝ) (ht : t ∈ Icc l u) : 0 < frozenTailEnergy μ (j+1) (Z t) :=
    pos_of_mul_pos_right (hd.trans_le (hband t ht)) (sq_nonneg _)
  have hc : ContinuousOn Z (Icc l u) := fun t ht =>
    ((hZ t ⟨hl.trans ht.1,ht.2.trans_lt hu⟩).mono
      (fun v hv => ⟨hl.trans hv.1,hv.2.trans_lt hu⟩)).continuousWithinAt
  have hcc (i : ℕ) : ContinuousOn (fun t => Z t i) (Icc l u) :=
    (coord i).continuous.comp_continuousOn hc
  have hE : ContinuousOn (fun t => frozenTailEnergy μ (j+1) (Z t)) (Icc l u) := by
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((wmul _ _).continuous.comp_continuousOn hc).inner hc
  have hf : ContinuousOn (fun t => effectiveSuffixDose μ Z j t) (Icc l u) :=
    (hcc j).neg.mul (((hcc (j+1)).pow 2).div hE (fun t ht => (hEc t ht).ne'))
  have hi : ContinuousOn (fun t : ℝ => 1/(T-t)) (Icc l u) :=
    continuousOn_const.div (continuous_const.sub continuous_id).continuousOn (fun t ht =>
      (sub_pos.mpr (ht.2.trans_lt hu)).ne')
  have hm : ∫ t in l..u, effectiveSuffixDose μ Z j t - 1/(T-t) ≤
      ∫ t in l..u, L*(1/(T-t)) := by
    apply intervalIntegral.integral_mono_on hlu ((hf.sub hi).intervalIntegrable_of_Icc hlu)
      ((continuousOn_const.mul hi).intervalIntegrable_of_Icc hlu)
    intro t ht
    have hA := sub_pos.mpr (ht.2.trans_lt hu)
    have hb : |Z t j| ≤ L/(T-t) := (le_div_iff₀ hA).2 (by rw [mul_comm]; exact hcap t ht)
    have hh := (effectiveSuffixDose_le_abs hμ.le hμ1 Z j t).trans hb
    rw [mul_one_div]
    linarith [div_nonneg zero_le_one hA.le]
  rw [intervalIntegral.integral_const_mul,integral_inv_remaining hlu hu] at hm
  linarith only [hdebt,hm]

private theorem block_clock_short {A B : ℝ} {clock : ℕ → ℝ}
    (hlin : ∀ n, clock n ≤ A+B*(n:ℝ)) (J : ℕ) :
    ∃ n ≥ J, clock (2*n+2)-clock (2*n) ≤ 2*B+1 := by
  by_contra! h
  have hs (n : ℕ) : clock (2*J)+(2*B+1)*(n:ℝ) ≤ clock (2*(J+n)) := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [Nat.cast_succ]
      have hstep := h (J+n) (Nat.le_add_right _ _)
      have hidx : 2*(J+(n+1)) = 2*(J+n)+2 := by omega
      change clock (2*J)+(2*B+1)*((n:ℝ)+1) ≤ clock (2*(J+(n+1)))
      rw [hidx]
      linarith only [hn,hstep]
  obtain ⟨n,hn⟩ := exists_nat_gt (A+2*B*(J:ℝ)-clock (2*J))
  have hfin := hlin (2*(J+n))
  push_cast at hfin
  nlinarith only [hn,hs n,hfin]

/-- Two non-overlapping charged intervals from consecutive upstream
boundaries, belonging to the same forward heating event. The downstream
suffix is uniformly cold from the beginning of the first interval to
the end of the second. In both intervals the receiving boundary itself
carries almost all the corresponding suffix energy. -/
theorem nonextendible_disjoint_cold_preheat_chain {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∃ N : ℕ, ∃ α : ℕ → ℝ, StrictMono α ∧ Tendsto α atTop (𝓝 T) ∧
      (∀ i, FirstEffectiveUnitHit μ a T Z (N+i) (α i)) ∧
      ∀ (η K H : ℝ) (J : ℕ), 0 < η →
        ∃ n ≥ J, ∃ l v w u : ℝ,
          α (2*n) ≤ l ∧ l < v ∧ v ≤ w ∧ w < u ∧ u ≤ α (2*n+2) ∧
          α (2*n+1) ≤ w ∧
          (∀ t ∈ Icc l u, properConeTail μ T Z t (N+2*n+2) ≤ η) ∧
          (∀ t ∈ Icc l v,
            1-η ≤ (Z t (N+2*n+1))^2/frozenTailEnergy μ (N+2*n+1) (Z t)) ∧
          (∀ t ∈ Icc w u,
            1-η ≤ (Z t (N+2*n+2))^2/frozenTailEnergy μ (N+2*n+2) (Z t)) ∧
          let upstream := ∫ t in l..v, effectiveSuffixDose μ Z (N+2*n) t - 1/(T-t)
          let downstream := ∫ t in w..u, effectiveSuffixDose μ Z (N+2*n+1) t - 1/(T-t)
          H < upstream ∧ H < downstream ∧
          K*(Real.log (T-l)-Real.log (T-v)) < upstream ∧
          K*(Real.log (T-w)-Real.log (T-u)) < downstream := by
  obtain ⟨N,α,hMono,hα,hcold⟩ := nonextendible_firstEffectiveUnitHits hμ hμ1 ha hZ hNo
  refine ⟨N,α,hMono,firstEffectiveUnitHits_tendsto_terminal hμ.le hμ1.le ha hZ hα,
    hα,?_⟩
  intro η K H J hη
  let clock := fun i => -Real.log (T-α i)
  let B := -Real.log (Real.sqrt μ)
  let D := 2*B+1
  let A := (N:ℝ)*B+Real.log ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  have hlin (i : ℕ) : clock i ≤ A+B*(i:ℝ) := by
    have hh := effective_unit_hit_log_clock_le_linear hμ hμ1.le hZ
      ⟨ha.1.trans (hα i).1.1,(hα i).1.2⟩ (N+i) (hα i).2.1.ge
    dsimp [clock,A,B]
    push_cast at hh
    linarith only [hh]
  have hB : 0 ≤ B := neg_nonneg.mpr (Real.log_nonpos (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.2 hμ1.le))
  have hD : 0 < D := by dsimp [D]; linarith
  let M := 1+max 0 (max H (max K 0*D))
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left (0:ℝ) (max H (max K 0*D))]
  have hMH : H < M := by
    dsimp [M]
    linarith [le_max_left H (max K 0*D),le_max_right (0:ℝ) (max H (max K 0*D))]
  have hMK : max K 0*D < M := by
    dsimp [M]
    linarith [le_max_right H (max K 0*D),le_max_right (0:ℝ) (max H (max K 0*D))]
  let L := Real.exp M
  have hL : 1 < L := Real.one_lt_exp_iff.2 hM
  let Q := 1+L*D
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let c := min η 1
  have hc : 0 < c := lt_min hη zero_lt_one
  let m := c*Real.exp (-2*M)
  have hm : 0 < m := mul_pos hc (Real.exp_pos _)
  have hmc : m < c := by
    dsimp [m]
    exact (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (by linarith)) hc).trans_eq (mul_one _)
  let d := m*Real.exp (-2*Q)
  have hd : 0 < d := mul_pos hm (Real.exp_pos _)
  have hdm : d < m := by
    dsimp [d]
    exact (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (by linarith)) hm).trans_eq (mul_one _)
  let seed := min d (d*η)
  have hseed0 : 0 < seed := lt_min hd (mul_pos hd hη)
  have hδ : 0 < T-a := sub_pos.mpr ha.2
  obtain ⟨P,hP⟩ := proper_uniform_square_tail
    (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
    continuousOn_const (div_pos hseed0 (sq_pos_of_pos hδ))
  have hseed (j : ℕ) (hj : P ≤ j) : properConeTail μ T Z a j < seed := by
    unfold properConeTail
    rw [mul_comm]
    apply (lt_div_iff₀ (sq_pos_of_pos hδ)).1
    exact (frozenTailEnergy_le_critical_tail hμ.le hμ1.le _ _).trans_lt
      (hP j hj 0 ⟨le_rfl,le_rfl⟩)
  obtain ⟨n,hn,hclock⟩ := block_clock_short hlin (max J P)
  let i := 2*n
  let j := N+i
  let s := α i
  let b := α (i+1)
  let e := α (i+2)
  have hsb : s ≤ b := hMono.monotone (Nat.le_succ i)
  have hbe : b ≤ e := hMono.monotone (Nat.le_succ (i+1))
  have heT : e < T := (hα (i+2)).1.2
  have hs0 : 0 ≤ s := ha.1.trans (hα i).1.1
  have hG : gap T s e ≤ D := by
    dsimp [clock] at hclock
    simpa [gap,s,e,i,D,neg_sub_neg,add_comm] using hclock
  have hstartJ : properConeTail μ T Z s (j+1) < 1 :=
    ((firstEffectiveUnitHit_cold hμ hμ1.le ha.1 hZ j (hα i) s
      ⟨(hα i).1.1,le_rfl⟩).trans_lt (hseed _ (by dsimp [j,i]; omega))).trans_le
      ((min_le_left _ _).trans ((hdm.trans hmc).le.trans (min_le_right _ _)))
  have hstart : properConeTail μ T Z b (j+2) < d := by
    have hb := firstEffectiveUnitHit_cold hμ hμ1.le ha.1 hZ (N+(i+1)) (hα (i+1)) b
      ⟨(hα (i+1)).1.1,le_rfl⟩
    have hh : properConeTail μ T Z b (j+2) ≤ properConeTail μ T Z a (j+2) := by
      simpa only [j,Nat.add_assoc] using hb
    exact (hh.trans_lt (hseed _ (by dsimp [j,i]; omega))).trans_le (min_le_left _ _)
  have hcold3 (t : ℝ) (ht : t ∈ Icc b e) : properConeTail μ T Z t (j+3) ≤ d*η := by
    have hh := hcold (i+1) t ⟨(hα (i+1)).1.1.trans ht.1,ht.2⟩
    have hhh : properConeTail μ T Z t (j+3) ≤ properConeTail μ T Z a (j+3) := by
      simpa only [j,Nat.add_assoc] using hh
    exact (hhh.trans (hseed _ (by dsimp [j,i]; omega)).le).trans (min_le_right _ _)
  have hhot : 1 ≤ properConeTail μ T Z e (j+2) := by
    have hh := effectiveUnitLevel_le_raw hμ.le hμ1.le heT.le Z (N+(i+2))
    rw [(hα (i+2)).2.1] at hh
    have hs' : 1 ≤ ((T-e)*|Z e (j+2)|)^2 := by
      apply (show (1:ℝ) ≤ 1^2 by norm_num).trans
      apply pow_le_pow_left₀ zero_le_one _ 2
      simpa only [e,j,Nat.add_assoc] using hh
    rw [mul_pow,sq_abs] at hs'
    exact hs'.trans (mul_le_mul_of_nonneg_left
      (square_coord_le_normalized_suffix hμ.le hμ1.le _ _) (sq_nonneg _))
  obtain ⟨p,hp,q,hq,hpq,hprobe,hprobeDebt,_,hfirst⟩ := terminal_effective_angular_band
    hμ hμ1.le hZ (hs0.trans hsb) hbe heT (j+1) hd hdm hstart
    ((hmc.le.trans (min_le_right _ _)).trans hhot) hcold3
  have hProbeExact : (Real.log m-Real.log d)/2 = Q := by
    change (Real.log m-Real.log (m*Real.exp (-2*Q)))/2 = Q
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  have hLG : L*gap T p q < Q := by
    have hh := (gap_le (hsb.trans hp.1) hq.2 hpq.le heT).trans hG
    dsimp [Q]
    linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hL.le)]
  have hProbeDebt : L*(Real.log (T-p)-Real.log (T-q)) <
      ∫ t in p..q, effectiveSuffixDose μ Z (j+1) t - 1/(T-t) := by
    rw [hprobeDebt,hProbeExact]
    exact hLG
  obtain ⟨r,hr,hraw⟩ := effective_excess_finds_hot_driver hμ hμ1.le hZ
    (hs0.trans (hsb.trans hp.1)) hpq.le (hq.2.trans_lt heT) (j+1) hd
    (fun t ht => (hprobe t ht).1) hProbeDebt
  have hpreHot : L^2 ≤ properConeTail μ T Z r (j+1) := by
    have hx := pow_le_pow_left₀ (zero_le_one.trans hL.le) hraw.le 2
    rw [mul_pow,sq_abs] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left
      (square_coord_le_normalized_suffix hμ.le hμ1.le _ _) (sq_nonneg _))
  have hpreCold (t : ℝ) (ht : t ∈ Icc s r) : properConeTail μ T Z t (j+2) ≤ c := by
    rcases le_or_gt t b with hb' | hb'
    · have hh := hcold i t ⟨(hα i).1.1.trans ht.1,hb'⟩
      have hh' := hh.trans (hseed (j+2) (by dsimp [j,i]; omega)).le
      exact hh'.trans ((min_le_left _ _).trans ((hdm.trans hmc).le))
    · rcases (ht.2.trans hr.2).lt_or_eq with ht' | ht'
      · exact (hfirst t ⟨hb'.le,ht'⟩).le.trans hmc.le
      · exact (hprobe t ⟨hpq.le.trans_eq ht'.symm,ht'.le⟩).2.1.trans hmc.le
  obtain ⟨l,hl,v,hv,hlv,hup,hupDebt,_,_⟩ :=
    terminal_effective_angular_band hμ hμ1.le hZ hs0
      (hsb.trans (hp.1.trans hr.1)) (hr.2.trans_lt (hq.2.trans_lt heT)) j
      zero_lt_one (by nlinarith [sq_nonneg (L-1)] : (1:ℝ) < L^2)
      hstartJ hpreHot hpreCold
  obtain ⟨w,hw,u,hu,hwu,hdown,hdownDebt,_,huFirst⟩ :=
    terminal_effective_angular_band hμ hμ1.le hZ (hs0.trans hsb) hbe heT
      (j+1) hm hmc (hstart.trans hdm) ((min_le_right _ _).trans hhot)
      (fun t ht => (hcold3 t ht).trans (mul_le_mul_of_nonneg_right hdm.le hη.le))
  have hqw : q ≤ w := by
    by_contra! h
    exact (not_lt_of_ge (hdown w ⟨le_rfl,hwu.le⟩).1) (hfirst w ⟨hw.1,h⟩)
  have hvw : v ≤ w := hv.2.trans (hr.2.trans hqw)
  have hWhole (t : ℝ) (ht : t ∈ Icc l u) : properConeTail μ T Z t (j+2) ≤ c := by
    rcases le_or_gt t b with ht' | ht'
    · have hs' := (hα i).1.1.trans (hl.1.trans ht.1)
      exact (hcold i t ⟨hs',ht'⟩).trans
        ((hseed (j+2) (by dsimp [j,i]; omega)).le.trans
          ((min_le_left _ _).trans (hdm.trans hmc).le))
    · rcases ht.2.lt_or_eq with ht'' | rfl
      · exact (huFirst t ⟨ht'.le,ht''⟩).le
      · exact (hdown t ⟨hwu.le,le_rfl⟩).2.1
  have hUpExact : (Real.log (L^2)-Real.log 1)/2 = M := by
    rw [Real.log_pow,Real.log_one]
    change ((2:ℝ)*Real.log (Real.exp M)-0)/2 = M
    rw [Real.log_exp]
    ring
  have hDownExact : (Real.log c-Real.log m)/2 = M := by
    change (Real.log c-Real.log (c*Real.exp (-2*M)))/2 = M
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hUpExact] at hupDebt
  rw [hDownExact] at hdownDebt
  have hmean (x y : ℝ) (hsx : s ≤ x) (hxy : x ≤ y) (hye : y ≤ e) :
      K*gap T x y < M :=
    ((mul_le_mul_of_nonneg_right (le_max_left K 0)
      (gap_nonneg hxy (hye.trans_lt heT))).trans
      (mul_le_mul_of_nonneg_left ((gap_le hsx hye hxy heT).trans hG)
        (le_max_right K 0))).trans_lt hMK
  have hUpAng : μ*c/1 ≤ η := by
    simp only [div_one]
    exact (mul_le_of_le_one_left hc.le hμ1.le).trans (min_le_left _ _)
  have hDownAng : μ*(m*η)/m ≤ η := by
    rw [mul_comm m η,←mul_assoc,mul_div_cancel_right₀ _ hm.ne']
    exact mul_le_of_le_one_left hη.le hμ1.le
  refine ⟨n,(le_max_left _ _).trans hn,l,v,w,u,hl.1,hlv,hvw,hwu,hu.2,hw.1,
    fun t ht => (hWhole t ht).trans (min_le_left _ _),
    fun t ht => (sub_le_sub_left hUpAng 1).trans (hup t ht).2.2,
    fun t ht => (sub_le_sub_left hDownAng 1).trans (hdown t ht).2.2,?_⟩
  rw [hupDebt,hdownDebt]
  exact ⟨hMH,hMH,hmean l v hl.1 hlv.le (hvw.trans (hwu.le.trans hu.2)),
    hmean w u (hsb.trans hw.1) hwu.le hu.2⟩

end Obukhov
