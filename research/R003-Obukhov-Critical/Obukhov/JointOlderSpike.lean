import Obukhov.OlderExposureAsymptotic

/-!
# Simultaneous older and successor spikes in a cold-ahead window

Exact amplitude/time scaling transports the checked unit stopping
threshold to a threshold proportional to successor exposure per time.
-/

open Set
open scoped Real

set_option autoImplicit false

noncomputable section
namespace Obukhov

private def olderScale (L : ℝ) (Z : ℝ → L2) (t : ℝ) : L2 := L⁻¹ • Z (t/L)

private lemma olderScale_coord (L : ℝ) (Z : ℝ → L2) (t : ℝ) (j : ℕ) :
    olderScale L Z t j = Z (t/L) j / L := by
  simp [olderScale, lp.coeFn_smul, div_eq_inv_mul]

private lemma olderScale_maps {L a b : ℝ} (hL : 0 < L) :
    MapsTo (fun t : ℝ => t/L) (Icc (L*a) (L*b)) (Icc a b) := by
  intro t ht
  exact ⟨(le_div_iff₀ hL).mpr (by simpa [mul_comm a L] using ht.1),
    (div_le_iff₀ hL).mpr (by simpa [mul_comm b L] using ht.2)⟩

private lemma olderScale_sol {μ L a b : ℝ} (hL : 0 < L) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) :
    ∀ t ∈ Icc (L*a) (L*b), HasDerivWithinAt (olderScale L Z) (F μ (olderScale L Z t))
      (Icc (L*a) (L*b)) t := by
  intro t ht
  have hmap := olderScale_maps (a := a) (b := b) hL
  have hD : HasDerivWithinAt (fun s : ℝ => s/L) L⁻¹ (Icc (L*a) (L*b)) t :=
    by simpa [one_div] using (hasDerivWithinAt_id t (Icc (L*a) (L*b))).div_const L
  have h := ((hZ (t/L) (hmap ht)).scomp t hD hmap).const_smul (L⁻¹)
  simpa [olderScale, Function.comp_def, F_smul, pow_two, smul_smul] using h

private lemma olderScale_neg_integral {L a b : ℝ} (hL : 0 < L)
    (Z : ℝ → L2) (j : ℕ) :
    (∫ t in (L*a)..(L*b), -(olderScale L Z t j)) = ∫ t in a..b, -(Z t j) := by
  simp only [olderScale_coord, ← neg_div, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div (fun t : ℝ => -(Z t j)) hL.ne', smul_eq_mul]
  simp only [mul_div_cancel_left₀ _ hL.ne']

/-- Large successor exposure in a cold-ahead window forces simultaneous
large old and successor magnitudes, without requiring the intermediate
shell to stay negative. -/
theorem older_joint_spike_window {μ a b η J L : ℝ} (hμ : 0 < μ) (hab : a < b)
    (hη : 0 ≤ η) (hL : 0 < L)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) (k : ℕ)
    (hV0 : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3)))
    (hStart : -(Z a (k+3)) < L)
    (hMass : (∫ t in a..b, -(Z t (k+3))) = J) (hScale : 4*L*(b-a)=J)
    (hSmall : ∀ t ∈ Icc a b, |Z t (k+4)| ≤ η)
    (hTime : μ*η^2*(b-a) < L/2) (hBig : 2*(2*π+1) ≤ Real.sqrt μ*J) :
    ∃ t ∈ Icc a b, J/(8*(b-a)) ≤ -(Z t (k+3)) ∧
      Real.sqrt μ*J/(b-a) ≤ |Z t (k+1)| := by
  let Y := olderScale L Z
  let A := L*a
  let B := L*b
  let w : ℝ → ℝ := fun t => -(Y t (k+2))
  let v : ℝ → ℝ := fun t => -(Y t (k+3))
  let z : ℝ → ℝ := fun t => -(Y t (k+4))
  let S := Real.sqrt μ
  let e := η/L
  have hAB : A ≤ B := mul_le_mul_of_nonneg_left hab.le hL.le
  have hZs := olderScale_sol hL hZ
  have hMap := olderScale_maps (a := a) (b := b) hL
  have hYc : ContinuousOn Y (Icc A B) := fun t ht => (hZs t ht).continuousWithinAt
  have hvc := ((coord (k+3)).continuous.comp_continuousOn hYc).neg
  have hvs : ∀ t, v t = -(Z (t/L) (k+3)) / L := by
    intro t
    change -(olderScale L Z t (k+3)) = _
    rw [olderScale_coord,neg_div]
  have hV : ∀ t ∈ Icc A B, 0 ≤ v t := fun t ht =>
    (hvs t).symm ▸ div_nonneg (hV0 _ (hMap ht)) hL.le
  have hStart' : v A < 1 := by
    rw [hvs]
    dsimp only [A]
    rw [mul_div_cancel_left₀ _ hL.ne', div_lt_one hL]
    exact hStart
  have hΔ : B-A = J/4 := by dsimp [A,B]; nlinarith only [hScale]
  have hJ0 : 0 < J := by nlinarith [mul_pos hL (sub_pos.mpr hab)]
  have hMass' : (∫ t in A..B, v t) = J :=
    (olderScale_neg_integral hL Z (k+3)).trans hMass
  have hMassLarge : B-A < ∫ t in A..B, v t := by rw [hΔ,hMass']; linarith
  have he : 0 ≤ e := div_nonneg hη hL.le
  have hz : ∀ t ∈ Icc A B, |z t| ≤ e := by
    intro t ht
    dsimp [z,Y,e]
    rw [abs_neg,olderScale_coord,abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right (hSmall _ (hMap ht)) hL.le
  have heTime : μ*e^2*(B-A) < 1/2 := by
    have h : μ*η^2*(b-a)/L < 1/2 :=
      (div_lt_iff₀ hL).mpr (by linarith only [hTime])
    convert h using 1
    dsimp [e,B,A]
    field_simp [hL.ne']
  have hD : ∀ t ∈ Icc A B, HasDerivWithinAt v (w t*v t-μ*z t^2) (Icc A B) t := by
    intro t ht
    have hd := (hasDerivWithinAt_coord (hZs t ht) (k+3)).neg
    simp only [F_apply,prev_succ] at hd
    convert hd using 1
    dsimp [w,v,z]
    ring
  have hp : ∀ r ∈ Icc A B, w r < 0 → ∀ t ∈ Icc r B, w t ≤ 0 := by
    intro r hr hw t ht
    have hsub : Icc r t ⊆ Icc A B := Icc_subset_Icc hr.1 ht.2
    exact (ahead_le hμ.le ht.1 (fun u hu => (hZs u (hsub hu)).mono hsub) k).trans
      (mul_nonpos_of_nonpos_of_nonneg hw.le (Real.exp_pos _).le)
  obtain ⟨c,d,hAc,hcd,hdB,hActive,hcost⟩ :=
    older_active_subinterval (v := v) (w := w) (z := z) hμ.le hAB he hvc hV hStart' hMassLarge hz heTime hD hp
  have hsub : Icc c d ⊆ Icc A B := Icc_subset_Icc hAc hdB
  have h := older_charge_active hμ hcd he (fun t ht => (hZs t (hsub ht)).mono hsub) (k+1)
    (fun t ht => by simpa [v,Nat.add_assoc] using hActive t ht)
    (fun t ht => by simpa [z,Nat.add_assoc] using hz t (hsub ht))
  let y : ℝ → ℝ := fun t => |Y t (k+1)|
  change 2*S*(∫ t in c..d, v t)-2*π-2*μ*e^2*(d-c) ≤ ∫ t in c..d, y t at h
  have hVmass : 3*J/4 ≤ ∫ t in c..d, v t := by rw [hMass',hΔ] at hcost; linarith
  have hError : 2*μ*e^2*(d-c) < 1 := by
    have hlen : d-c ≤ B-A := by linarith
    have heL := mul_le_mul_of_nonneg_left hlen (show 0 ≤ μ*e^2 by positivity)
    linarith
  have hS : 0 < S := Real.sqrt_pos.mpr hμ
  have hcJ : S*J ≤ ∫ t in c..d, y t := by
    have hVmul := mul_le_mul_of_nonneg_left hVmass (show 0 ≤ 2*S by positivity)
    change 2*(2*π+1) ≤ S*J at hBig
    linarith only [h,hError,hVmul,hBig]
  have hyc : ContinuousOn y (Icc c d) :=
    (((coord (k+1)).continuous.comp_continuousOn hYc).abs).mono hsub
  obtain ⟨q,hq,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c,left_mem_Icc.mpr hcd⟩ hyc
  have hyq : 0 ≤ y q := abs_nonneg _
  have hyI : IntervalIntegrable y MeasureTheory.volume c d :=
    (by simpa only [uIcc_of_le hcd] using hyc : ContinuousOn y (uIcc c d)).intervalIntegrable
  have hm := intervalIntegral.integral_mono_on hcd hyI
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) c d :
      IntervalIntegrable (fun _ : ℝ => y q) MeasureTheory.volume c d)
    (fun t ht => hmax ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hm' : S*J ≤ (B-A)*y q := hcJ.trans
    (hm.trans (mul_le_mul_of_nonneg_right (by linarith) hyq))
  let t := q/L
  refine ⟨t,hMap (hsub hq),?_,?_⟩
  · have htV := hActive q hq
    rw [hvs] at htV
    have hv := (le_div_iff₀ hL).mp htV
    have hδ8 : 0 < 8*(b-a) := mul_pos (by norm_num) (sub_pos.mpr hab)
    apply (div_le_iff₀ hδ8).mpr
    have hmul := mul_le_mul_of_nonneg_right hv hδ8.le
    change J ≤ -(Z (q/L) (k+3)) * (8*(b-a))
    nlinarith only [hmul,hScale]
  · apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    change S*J ≤ |Z (q/L) (k+1)| *(b-a)
    dsimp [A,B,y,Y] at hm'
    rw [olderScale_coord,abs_div,abs_of_pos hL] at hm'
    convert hm' using 1
    field_simp [hL.ne']

private lemma spike_lift_onClosed {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1,ht.2.trans_lt hS⟩).mono (fun _ hs => ⟨hs.1,hs.2.trans_lt hS⟩)

private lemma spike_lift_negative_cont {S : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (k : ℕ) :
    ContinuousOn (fun t => negPart (Z t) k) (Icc 0 S) := by
  unfold negPart
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  exact hmax.comp_continuousOn (((coord k).continuous.comp_continuousOn hZc).neg.prodMk
      continuousOn_const)

private lemma spike_lift_split {S a b : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a + (∫ t in a..b, negPart (Z t) k) = negExposure Z k b := by
  have hn := spike_lift_negative_cont hZc k
  have h₁ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume 0 a :=
    (hn.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume a b :=
    (hn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

private lemma spike_lift_mono {S a b : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a ≤ negExposure Z k b := by
  have h := spike_lift_split hZc ha hab hb k
  have hnonneg : 0 ≤ ∫ t in a..b, negPart (Z t) k :=
    intervalIntegral.integral_nonneg hab (fun _ _ => le_max_right _ _)
  linarith

private lemma spike_before_hit_pos {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hHit : OlderFirstHit Z T (j+2) H τ)
    {s : ℝ} (hs : s ∈ Ico 0 τ) : 0 < -(Z s (j+2)) := by
  by_contra! hnonneg
  have hD := spike_lift_onClosed hZ hHit.1.2
  have hZc : ContinuousOn Z (Icc 0 τ) := fun t ht => (hD t ht).continuousWithinAt
  have hzero : (∫ t in s..τ, negPart (Z t) (j+2)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2.le] at ht
    have hsub := Icc_subset_Icc hs.1 ht.2
    have he := ahead_le hμ ht.1 (fun u hu => (hD u (hsub hu)).mono hsub) j
    exact max_eq_right (he.trans (mul_nonpos_of_nonpos_of_nonneg hnonneg (Real.exp_pos _).le))
  have h := spike_lift_split hZc hs.1 hs.2.le le_rfl (j+2)
  rw [hzero,add_zero,hHit.2.1] at h
  exact (hHit.2.2 s hs).ne h

private lemma spike_through_hit_nonneg {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hH : 0 < H)
    (hHit : OlderFirstHit Z T (j+2) H τ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    0 ≤ -(Z s (j+2)) := by
  rcases hs.2.lt_or_eq with hlt | he
  · exact (spike_before_hit_pos hμ hZ hHit ⟨hs.1,hlt⟩).le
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
      (spike_lift_onClosed hZ hHit.1.2 t ht).continuousWithinAt).neg)
  have hmem : τ ∈ closure (Ico 0 τ) := by
    rw [closure_Ico hτ.ne]; exact right_mem_Icc.mpr hτ.le
  exact ContinuousWithinAt.closure_le (f := fun _ => 0) (g := fun t => -(Z t (j+2))) hmem
    continuousWithinAt_const ((hc τ hs).mono Ico_subset_Icc_self)
    (fun t ht => (spike_before_hit_pos hμ hZ hHit ht).le)


/-- Every sufficiently late variable first-hit window of an unbounded
critical trajectory contains simultaneous older and successor spikes.
The lower bound scales with the logarithmic envelope divided by the length
of that very window. -/
theorem joint_older_spike_of_unbounded {μ T ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hε : 0 < ε) (hε1 : ε < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ N ≥ 1, ∃ τ : ℕ → ℝ,
      (∀ n, OlderFirstHit Z T (N+n) (ε*olderLogEnvelope (Z 0) (N+n)) (τ n)) ∧
      (∀ n, τ n < τ (n+1)) ∧
      ∀ n, ∃ t ∈ Icc (τ (n+1)) (τ (n+2)),
        (ε*olderLogEnvelope (Z 0) (N+(n+2))-1)/(8*(τ (n+2)-τ (n+1))) ≤ -(Z t (N+(n+2))) ∧
        Real.sqrt μ*(ε*olderLogEnvelope (Z 0) (N+(n+2))-1)/(τ (n+2)-τ (n+1)) ≤ |Z t (N+n)| := by
  let δ := 1/(4*(1+T))
  let S := Real.sqrt μ
  have hS : 0 < S := Real.sqrt_pos.mpr hμ
  have hden : 0 < 4*(1+T) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    apply (div_lt_iff₀ hden).2
    linarith
  have hδT : T*δ < 1/4 := by
    dsimp [δ]
    rw [show T*(1/(4*(1+T)))=T/(4*(1+T)) by ring]
    apply (div_lt_iff₀ hden).2
    linarith
  let M := max (4*T) (2*(2*π+1)/S)+2
  obtain ⟨N,hN,τ,hLarge,hτ,hord,hsmall,_,_⟩ :=
    older_variable_hits hμ hμ1 hT hε hε1 hZ hunbd hδ (hδT.trans (by norm_num)) M
  refine ⟨N,hN,τ,hτ,hord,fun n => ?_⟩
  let k := N+n-1
  have hk₁ : k+1=N+n := by dsimp [k]; omega
  have hk₂ : k+2=N+(n+1) := by omega
  have hk₃ : k+3=N+(n+2) := by omega
  have hk₄ : k+4=N+(n+3) := by omega
  let a := τ (n+1)
  let b := τ (n+2)
  let c := τ (n+3)
  let H := ε*olderLogEnvelope (Z 0) (N+(n+1))
  let G := ε*olderLogEnvelope (Z 0) (N+(n+2))
  let Q := ε*olderLogEnvelope (Z 0) (N+(n+3))
  have ha : OlderFirstHit Z T (k+2) H a := by rw [hk₂]; exact hτ (n+1)
  have hb : OlderFirstHit Z T (k+3) G b := by rw [hk₃]; exact hτ (n+2)
  have hc : OlderFirstHit Z T (k+4) Q c := by rw [hk₄]; exact hτ (n+3)
  have hab : a < b := hord (n+1)
  have hbc : b < c := hord (n+2)
  have hG : M < G := hLarge (n+2)
  have hG0 : 0 < G := by dsimp [M] at hG; linarith [le_max_left (4*T) (2*(2*π+1)/S)]
  have hDb := spike_lift_onClosed hZ hb.1.2
  have hDab : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
    fun t ht => (hDb t (Icc_subset_Icc_left ha.1.1 ht)).mono (Icc_subset_Icc_left ha.1.1)
  have hV : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3)) := fun t ht =>
    spike_through_hit_nonneg hμ.le hZ (j := k+1) hG0 hb ⟨ha.1.1.trans ht.1,ht.2⟩
  have hZc : ContinuousOn Z (Icc 0 b) := fun t ht => (hDb t ht).continuousWithinAt
  have hBeg := negPart_le_exposure hμ.le ha.1.1 (spike_lift_onClosed hZ ha.1.2)
    (k+2) (right_mem_Icc.mpr ha.1.1)
  rw [ha.2.1] at hBeg
  have hU : negPart (Z 0) (k+3)*Real.exp H ≤ δ := by rw [hk₃]; exact hsmall (n+1) (n+2) (by omega)
  let η := negPart (Z 0) (k+4)*Real.exp G
  have hη : η ≤ δ := by dsimp [η]; rw [hk₄]; exact hsmall (n+2) (n+3) (by omega)
  have hη0 : 0 ≤ η := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hSmall : ∀ t ∈ Icc a b, |Z t (k+4)| ≤ η := by
    intro t ht
    have ht' : t ∈ Icc 0 b := ⟨ha.1.1.trans ht.1,ht.2⟩
    have hn := spike_before_hit_pos hμ.le hZ (j := k+2) hc ⟨ht'.1,ht.2.trans_lt hbc⟩
    have hl := negPart_le_exposure hμ.le (ha.1.1.trans hab.le) hDb (k+3) ht'
    have hm := spike_lift_mono hZc ht'.1 ht'.2 le_rfl (k+3)
    rw [hb.2.1] at hm
    exact (abs_of_neg (neg_pos.mp hn)).le.trans ((le_max_left _ _).trans
      (hl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) (le_max_right _ _))))
  have hr := negExposure_recurrence hμ.le ha.1.1 ha.1.2.le (spike_lift_onClosed hZ ha.1.2) (k+2)
  rw [ha.2.1] at hr
  have hEq : (∫ t in a..b, negPart (Z t) (k+3)) = ∫ t in a..b, -(Z t (k+3)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact max_eq_left (hV t (by simpa [uIcc_of_le hab.le] using ht))
  have hs := spike_lift_split hZc ha.1.1 hab.le le_rfl (k+3)
  rw [hEq,hb.2.1] at hs
  let J := ∫ t in a..b, -(Z t (k+3))
  have hu := (mul_le_mul_of_nonneg_left hU hT.le).trans (hδT.le)
  have hJ : G-1 ≤ J := by
    change negExposure Z (k+3) a + J = G at hs
    linarith
  have hJlarge : 4*T < J := by
    dsimp [M] at hG
    linarith [le_max_left (4*T) (2*(2*π+1)/S)]
  have hBig0 : 2*(2*π+1)/S < J := by
    dsimp [M] at hG
    linarith [le_max_right (4*T) (2*(2*π+1)/S)]
  have hBig := ((div_lt_iff₀ hS).mp hBig0).le
  let L := J/(4*(b-a))
  have hLden : 0 < 4*(b-a) := mul_pos (by norm_num) (sub_pos.mpr hab)
  have hL : 0 < L := div_pos (by linarith) hLden
  have hScale : 4*L*(b-a)=J := by
    calc
      _ = L*(4*(b-a)) := by ring
      _ = J := div_mul_cancel₀ J hLden.ne'
  have hdt : b-a ≤ T := by linarith [ha.1.1,hb.1.2]
  have hL1 : 1 < L := by
    dsimp [L]
    apply (lt_div_iff₀ hLden).mpr
    linarith
  have hStart : -(Z a (k+3)) < L :=
    (le_max_left _ _).trans_lt (hBeg.trans_lt (hU.trans_lt (hδ1.trans hL1)))
  have hηsq : η^2 ≤ η := by nlinarith [mul_nonneg hη0 (sub_nonneg.mpr (hη.trans hδ1.le))]
  have hTime : μ*η^2*(b-a) < L/2 := calc
    _ ≤ η^2*(b-a) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le)) hμ1
    _ ≤ η*T := mul_le_mul hηsq hdt (sub_nonneg.mpr hab.le) hη0
    _ ≤ T*δ := by rw [mul_comm η T]; exact mul_le_mul_of_nonneg_left hη hT.le
    _ < _ := by linarith
  obtain ⟨t,ht,hnew,hold⟩ := older_joint_spike_window hμ hab hη0 hL hDab k hV hStart
    (show (∫ s in a..b, -(Z s (k+3)))=J from rfl) hScale hSmall hTime
    (by change 2*(2*π+1) ≤ S*J; nlinarith only [hBig])
  rw [hk₃] at hnew
  rw [hk₁] at hold
  refine ⟨t,ht,?_,?_⟩
  · exact (div_le_div_of_nonneg_right hJ
      (mul_nonneg (show (0:ℝ)≤8 by norm_num) (sub_nonneg.mpr hab.le))).trans hnew
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hS.le)
      (sub_nonneg.mpr hab.le)).trans hold

end Obukhov

