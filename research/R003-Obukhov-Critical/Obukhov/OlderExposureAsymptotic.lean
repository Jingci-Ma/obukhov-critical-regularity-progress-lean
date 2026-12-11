import Obukhov.OlderExposure

/-!
# Lift of the signed older-shell estimate to exposure-hit windows
-/

open Set Filter
open scoped Real Topology

set_option autoImplicit false

noncomputable section

namespace Obukhov

/-- First proper hit of an arbitrary positive exposure level. -/
def OlderFirstHit (Z : ℝ → L2) (T : ℝ) (k : ℕ) (H t : ℝ) : Prop :=
  t ∈ Ico 0 T ∧ negExposure Z k t = H ∧
    ∀ u ∈ Ico 0 t, negExposure Z k u < H

private lemma older_lift_onClosed {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1,ht.2.trans_lt hS⟩).mono (fun _ hs => ⟨hs.1,hs.2.trans_lt hS⟩)

private lemma older_lift_negative_cont {S : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (k : ℕ) :
    ContinuousOn (fun t => negPart (Z t) k) (Icc 0 S) := by
  unfold negPart
  have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  exact hmax.comp_continuousOn (((coord k).continuous.comp_continuousOn hZc).neg.prodMk
      continuousOn_const)

private lemma older_lift_exp_cont {S : ℝ} {Z : ℝ → L2} (hS : 0 ≤ S)
    (hZc : ContinuousOn Z (Icc 0 S)) (k : ℕ) :
    ContinuousOn (negExposure Z k) (Icc 0 S) := by
  let U := clampPath hS Z
  have hU := continuous_clampPath hS hZc
  have hu : Continuous (fun t => negPart (U t) k) :=
    (continuous_coord_comp hU k).neg.max continuous_const
  apply (continuous_primitive' hu (0 : ℝ)).continuousOn.congr
  intro t ht
  unfold negExposure
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  simp [U, clampPath_of_mem hS Z (Icc_subset_Icc_right ht.2 hs)]

private lemma older_lift_split {S a b : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a + (∫ t in a..b, negPart (Z t) k) = negExposure Z k b := by
  have hn := older_lift_negative_cont hZc k
  have h₁ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume 0 a :=
    (hn.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => negPart (Z t) k) MeasureTheory.volume a b :=
    (hn.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

private lemma older_lift_mono {S a b : ℝ} {Z : ℝ → L2}
    (hZc : ContinuousOn Z (Icc 0 S)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (k : ℕ) :
    negExposure Z k a ≤ negExposure Z k b := by
  have h := older_lift_split hZc ha hab hb k
  have hnonneg : 0 ≤ ∫ t in a..b, negPart (Z t) k :=
    intervalIntegral.integral_nonneg hab (fun _ _ => le_max_right _ _)
  linarith

/-- A first hit of any positive level exists once the level is exceeded. -/
theorem exists_olderFirstHit {μ T S H : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S ∈ Ico 0 T)
    {k : ℕ} (hH : 0 < H) (hlt : H < negExposure Z k S) :
    ∃ t, OlderFirstHit Z T k H t := by
  have hZc : ContinuousOn Z (Icc 0 S) := fun t ht => (older_lift_onClosed hZ hS.2 t ht).continuousWithinAt
  have hc := older_lift_exp_cont hS.1 hZc k
  let K : Set ℝ := Icc 0 S ∩ (negExposure Z k) ⁻¹' Ici H
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hKn : K.Nonempty := ⟨S,right_mem_Icc.mpr hS.1,hlt.le⟩
  obtain ⟨τ,hτ,hmin⟩ := hK.exists_isLeast hKn
  have hA0 : negExposure Z k 0 = 0 := by simp [negExposure]
  have hA : H ≤ negExposure Z k τ := hτ.2
  have hτI : τ ∈ Icc 0 S := hτ.1
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hτI.1 (hc.mono (Icc_subset_Icc_right hτI.2))
    (show H ∈ Icc (negExposure Z k 0) (negExposure Z k τ) from ⟨by rw [hA0]; exact hH.le,hA⟩)
  have huK : u ∈ K := ⟨Icc_subset_Icc_right hτI.2 hu,hu'.ge⟩
  have he : u = τ := hu.2.antisymm (hmin huK)
  refine ⟨τ,⟨hτI.1,hτI.2.trans_lt hS.2⟩,by simpa [he] using hu',fun t ht => ?_⟩
  by_contra! hn
  exact (not_le_of_gt ht.2) (hmin (show t ∈ K from ⟨⟨ht.1,ht.2.le.trans hτI.2⟩,hn⟩))

private lemma older_before_hit_pos {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hHit : OlderFirstHit Z T (j+2) H τ)
    {s : ℝ} (hs : s ∈ Ico 0 τ) : 0 < -(Z s (j+2)) := by
  by_contra! hnonneg
  have hD := older_lift_onClosed hZ hHit.1.2
  have hZc : ContinuousOn Z (Icc 0 τ) := fun t ht => (hD t ht).continuousWithinAt
  have hzero : (∫ t in s..τ, negPart (Z t) (j+2)) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2.le] at ht
    have hsub := Icc_subset_Icc hs.1 ht.2
    have he := ahead_le hμ ht.1 (fun u hu => (hD u (hsub hu)).mono hsub) j
    exact max_eq_right (he.trans (mul_nonpos_of_nonpos_of_nonneg hnonneg (Real.exp_pos _).le))
  have h := older_lift_split hZc hs.1 hs.2.le le_rfl (j+2)
  rw [hzero,add_zero,hHit.2.1] at h
  exact (hHit.2.2 s hs).ne h

private lemma older_through_hit_nonneg {μ T H τ : ℝ} {Z : ℝ → L2} (hμ : 0 ≤ μ)
    (hZ : IsPreterminalSolution μ T Z) {j : ℕ} (hH : 0 < H)
    (hHit : OlderFirstHit Z T (j+2) H τ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    0 ≤ -(Z s (j+2)) := by
  rcases hs.2.lt_or_eq with hlt | he
  · exact (older_before_hit_pos hμ hZ hHit ⟨hs.1,hlt⟩).le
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
      (older_lift_onClosed hZ hHit.1.2 t ht).continuousWithinAt).neg)
  have hmem : τ ∈ closure (Ico 0 τ) := by
    rw [closure_Ico hτ.ne]; exact right_mem_Icc.mpr hτ.le
  exact ContinuousWithinAt.closure_le (f := fun _ => 0) (g := fun t => -(Z t (j+2))) hmem
    continuousWithinAt_const ((hc τ hs).mono Ico_subset_Icc_self)
    (fun t ht => (older_before_hit_pos hμ hZ hHit ht).le)

/-- The checked whole-window estimate applies to three consecutive ordered
first hits. The future hits ensure that the active shell is nonnegative in
the sign-reversed variables and the following shell is still small. -/
theorem older_charge_three_hits {μ T a b c H J Q : ℝ} (hμ : 0 < μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (k : ℕ)
    (ha : OlderFirstHit Z T (k+2) H a) (hb : OlderFirstHit Z T (k+3) J b)
    (hc : OlderFirstHit Z T (k+4) Q c) (hJ : 0 < J) (hab : a < b) (hbc : b < c)
    (hStart : negPart (Z 0) (k+3)*Real.exp H < 1)
    (hMass : b-a < J-T*negPart (Z 0) (k+3)*Real.exp H)
    (hTime : μ*(negPart (Z 0) (k+4)*Real.exp J)^2*(b-a) < 1/2) :
    2*Real.sqrt μ*(J-T*negPart (Z 0) (k+3)*Real.exp H-(b-a))-2*π-
      2*μ*(negPart (Z 0) (k+4)*Real.exp J)^2*(b-a) ≤ ∫ t in a..b, |Z t (k+1)| := by
  let eta := negPart (Z 0) (k+4)*Real.exp J
  have heta : 0 ≤ eta := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hDb := older_lift_onClosed hZ hb.1.2
  have hDab : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
    fun t ht => (hDb t (Icc_subset_Icc_left ha.1.1 ht)).mono (Icc_subset_Icc_left ha.1.1)
  have hV : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3)) := fun t ht =>
    older_through_hit_nonneg hμ.le hZ (j := k+1) hJ hb ⟨ha.1.1.trans ht.1,ht.2⟩
  have hZc : ContinuousOn Z (Icc 0 b) := fun t ht => (hDb t ht).continuousWithinAt
  have hBeg := negPart_le_exposure hμ.le ha.1.1 (older_lift_onClosed hZ ha.1.2)
    (k+2) (right_mem_Icc.mpr ha.1.1)
  rw [ha.2.1] at hBeg
  have hBeg' : -(Z a (k+3)) < 1 := (le_max_left _ _).trans_lt (hBeg.trans_lt hStart)
  have hSmall : ∀ t ∈ Icc a b, |Z t (k+4)| ≤ eta := by
    intro t ht
    have ht' : t ∈ Icc 0 b := ⟨ha.1.1.trans ht.1,ht.2⟩
    have hneg := older_before_hit_pos hμ.le hZ (j := k+2) hc ⟨ht'.1,ht.2.trans_lt hbc⟩
    have hL := negPart_le_exposure hμ.le (ha.1.1.trans hab.le) hDb (k+3) ht'
    have hMono := older_lift_mono hZc ht'.1 ht'.2 le_rfl (k+3)
    rw [hb.2.1] at hMono
    have hfinal := hL.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hMono) (le_max_right _ _))
    exact (abs_of_neg (neg_pos.mp hneg)).le.trans ((le_max_left _ _).trans hfinal)
  have hrec := negExposure_recurrence hμ.le ha.1.1 ha.1.2.le (older_lift_onClosed hZ ha.1.2) (k+2)
  rw [ha.2.1] at hrec
  have hEq : (∫ t in a..b, negPart (Z t) (k+3)) = ∫ t in a..b, -(Z t (k+3)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact max_eq_left (hV t (by simpa [uIcc_of_le hab.le] using ht))
  have hsplit := older_lift_split hZc ha.1.1 hab.le le_rfl (k+3)
  rw [hEq,hb.2.1] at hsplit
  have hbnd : J - T*negPart (Z 0) (k+3)*Real.exp H ≤ ∫ t in a..b, -(Z t (k+3)) := by
    linarith
  have hCharge := older_charge_window hμ hab.le heta hDab k hV hBeg'
    (hMass.trans_le hbnd) hSmall hTime
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hbnd (b-a)) (show 0 ≤ 2*Real.sqrt μ by positivity)
  dsimp [eta] at hCharge
  linarith only [hCharge,hmul]

private lemma older_initial_tendsto (z : L2) : Tendsto (negPart z) atTop (𝓝 0) := by
  have hh := (summable_sq z).tendsto_atTop_zero
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall (fun _ => hc.trans_le (le_max_right _ _))
  · intro c hc
    have he : ∀ᶠ j : ℕ in atTop, z j ^ 2 < c ^ 2 :=
      hh.eventually (eventually_lt_nhds (show 0 < c^2 by positivity))
    filter_upwards [he] with j hj
    unfold negPart
    exact max_lt (by nlinarith) hc

/-- Infimum of the logarithmic initial smallness over shells at or above
the chosen index. Under eventual strict negativity it tends to infinity. -/
def olderLogEnvelope (z : L2) (n : ℕ) : ℝ :=
  sInf {l : ℝ | ∃ j ≥ n, l = Real.log (1/negPart z j)}

private lemma older_log_facts {z : L2} {N : ℕ}
    (hpos : ∀ j ≥ N, 0 < negPart z j) (hsmall : ∀ j ≥ N, negPart z j ≤ 1) :
    (∀ n ≥ N, ∀ j ≥ n, olderLogEnvelope z n ≤ Real.log (1/negPart z j)) ∧
    (∀ n ≥ N, ∀ m ≥ n, olderLogEnvelope z n ≤ olderLogEnvelope z m) ∧
    Tendsto (olderLogEnvelope z) atTop atTop := by
  have hb : ∀ n ≥ N, BddBelow {l : ℝ | ∃ j ≥ n, l = Real.log (1/negPart z j)} := by
    intro n hn
    refine ⟨0, ?_⟩
    rintro l ⟨j,hj,rfl⟩
    exact Real.log_nonneg ((le_div_iff₀ (hpos j (hn.trans hj))).mpr (by simpa using hsmall j (hn.trans hj)))
  have hn (n : ℕ) : ({l : ℝ | ∃ j ≥ n, l = Real.log (1/negPart z j)} : Set ℝ).Nonempty :=
    ⟨_,n,le_rfl,rfl⟩
  have hpoint : ∀ n ≥ N, ∀ j ≥ n, olderLogEnvelope z n ≤ Real.log (1/negPart z j) := by
    intro n hn' j hj
    exact csInf_le (hb n hn') ⟨j,hj,rfl⟩
  refine ⟨hpoint, ?_, tendsto_atTop.2 fun c => ?_⟩
  · intro n hn' m hm
    apply le_csInf (hn m)
    intro l hl
    obtain ⟨j,hj,he⟩ := hl
    rw [he]
    exact hpoint n hn' j (hm.trans hj)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((older_initial_tendsto z).eventually (eventually_lt_nhds (Real.exp_pos (-c))))
  refine eventually_atTop.2 ⟨max N M, fun n hN => ?_⟩
  refine le_csInf (hn n) (fun l hl => ?_)
  obtain ⟨j,hj,rfl⟩ := hl
  have hp := hpos j ((le_max_left _ _).trans (hN.trans hj))
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  apply (le_div_iff₀ hp).mpr
  have h := mul_le_mul_of_nonneg_left (hM j ((le_max_right _ _).trans (hN.trans hj))).le (Real.exp_pos c).le
  simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using h

/-- A sufficiently high logarithmic envelope produces a monotone sequence
of diverging proper exposure thresholds with small forward amplitude. The
time sequence is strictly ordered. -/
theorem older_variable_hits {μ T ε : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (hδT : T*δ < 1) (M : ℝ) :
    ∃ N ≥ 1, ∃ τ : ℕ → ℝ,
      (∀ n, M < ε*olderLogEnvelope (Z 0) (N+n)) ∧
      (∀ n, OlderFirstHit Z T (N+n) (ε*olderLogEnvelope (Z 0) (N+n)) (τ n)) ∧
      (∀ n, τ n < τ (n+1)) ∧
      (∀ n m, n ≤ m → negPart (Z 0) (N+m) * Real.exp (ε*olderLogEnvelope (Z 0) (N+n)) ≤ δ) ∧
      Monotone (fun n => olderLogEnvelope (Z 0) (N+n)) ∧
      Tendsto (olderLogEnvelope (Z 0)) atTop atTop := by
  obtain ⟨K,hK⟩ := exposure_log_lower_of_unbounded hμ hμ1 hT hZ hunbd
  obtain ⟨P,hP⟩ := eventually_atTop.1
    ((older_initial_tendsto (Z 0)).eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)))
  let N₀ := max (K+1) P
  have hp : ∀ j ≥ N₀, 0 < negPart (Z 0) j := by
    intro j hj
    have hjk : K+1 ≤ j := (le_max_left _ _).trans hj
    have he : j-1+1=j := by omega
    simpa [he] using (hK (j-1) (by omega)).1
  obtain ⟨hpoint,hmono,hlim⟩ := older_log_facts hp
    (fun j hj => (hP j ((le_max_right _ _).trans hj)).le)
  let R : ℝ := max ((max M 1 + 1)/ε) (-Real.log δ/(1-ε))
  obtain ⟨V,hV⟩ := eventually_atTop.1 (tendsto_atTop.1 hlim R)
  let N := max N₀ V
  have hNN : N₀ ≤ N := le_max_left _ _
  have hNV : V ≤ N := le_max_right _ _
  have hNH : ∀ n, N ≤ N+n := fun n => Nat.le_add_right N n
  have hR (n : ℕ) : R ≤ olderLogEnvelope (Z 0) (N+n) := hV _ (hNV.trans (hNH n))
  have hLarge (n : ℕ) : max M 1 < ε*olderLogEnvelope (Z 0) (N+n) := by
    have h' : (max M 1+1)/ε ≤ olderLogEnvelope (Z 0) (N+n) := (le_max_left _ _).trans (hR n)
    have he := (div_le_iff₀ hε).mp h'
    nlinarith only [he]
  have hLeak (n m : ℕ) (hnm : n≤m) :
      negPart (Z 0) (N+m)*Real.exp (ε*olderLogEnvelope (Z 0) (N+n)) ≤ δ := by
    let L := olderLogEnvelope (Z 0) (N+n)
    have hLm : L ≤ Real.log (1/negPart (Z 0) (N+m)) := hpoint _ (hNN.trans (hNH n)) _
      (Nat.add_le_add_left hnm N)
    have ham := hp _ (hNN.trans (hNH m))
    have hA := (Real.exp_le_exp.mpr hLm)
    rw [Real.exp_log (show 0 < 1/negPart (Z 0) (N+m) by positivity)] at hA
    have hAle : negPart (Z 0) (N+m) ≤ Real.exp (-L) := by
      rw [Real.exp_neg, le_inv_comm₀ ham (Real.exp_pos _)]
      simpa [one_div] using hA
    have hR' : -(Real.log δ)/(1-ε) ≤ L := (le_max_right _ _).trans (hR n)
    have hδ' : -(1-ε)*L ≤ Real.log δ := by
      have he := (div_le_iff₀ (sub_pos.mpr hε1)).mp hR'
      nlinarith only [he]
    calc
      _ ≤ Real.exp (-L)*Real.exp (ε*L) :=
        mul_le_mul_of_nonneg_right hAle (Real.exp_pos _).le
      _ = Real.exp (-(1-ε)*L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ δ := by
        rw [← Real.exp_log hδ]
        exact Real.exp_le_exp.mpr hδ'
  have hEach (n : ℕ) : ∃ t, OlderFirstHit Z T (N+n) (ε*olderLogEnvelope (Z 0) (N+n)) t := by
    have hKn : K ≤ N+n := by dsimp [N,N₀] at *; omega
    obtain ⟨hapos,S,hS,hSlog⟩ := hK _ hKn
    have hz := hLeak n (n+1) (Nat.le_succ _)
    have hz' := (mul_le_mul_of_nonneg_left hz hT.le).trans_lt hδT
    have hH : ε*olderLogEnvelope (Z 0) (N+n) < Real.log (1/(T*negPart (Z 0) (N+n+1))) := by
      have ha : 0 < T*negPart (Z 0) (N+n+1) := mul_pos hT hapos
      apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
      apply (lt_div_iff₀ ha).mpr
      simp only [Nat.add_assoc] at hz' ⊢
      nlinarith only [hz']
    exact exists_olderFirstHit hZ hS
      (zero_lt_one.trans ((le_max_right _ _).trans_lt (hLarge n))) (hH.trans hSlog)
  choose τ hτ using hEach
  refine ⟨N, ?_, τ, fun n => (le_max_left _ _).trans_lt (hLarge n), hτ, ?_, hLeak, ?_, hlim⟩
  · dsimp [N,N₀]
    omega
  · intro n
    by_contra! hn
    have ht := (hτ (n+1)).1
    have hA : negExposure Z (N+n) (τ (n+1)) ≤ ε*olderLogEnvelope (Z 0) (N+n) := by
      rcases hn.lt_or_eq with hlt | heq
      · exact ((hτ n).2.2 _ ⟨ht.1,hlt⟩).le
      · rw [heq,(hτ n).2.1]
    have hrec := negExposure_recurrence hμ.le ht.1 ht.2.le (older_lift_onClosed hZ ht.2) (N+n)
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA)
      (mul_nonneg hT.le (show 0 ≤ negPart (Z 0) (N+n+1) from le_max_right _ _))
    have hlimit := (mul_le_mul_of_nonneg_left (hLeak n (n+1) (Nat.le_succ _)) hT.le).trans_lt hδT
    have hh := hrec.trans hmul
    simp only [Nat.add_assoc] at hh hlimit
    have hcon := (hτ (n+1)).2.1
    have hlarge := (le_max_right M 1).trans_lt (hLarge (n+1))
    nlinarith [hcon]
  · intro n m hnm
    exact hmono _ (hNN.trans (hNH n)) _ (Nat.add_le_add_left hnm N)

/-- On every sufficiently late variable-threshold window, a putative
finite-time unbounded solution has an older absolute-exposure charge
proportional to the diverging initial logarithmic envelope. -/
theorem older_variable_window_charge_of_unbounded {μ T ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hε : 0 < ε) (hε1 : ε < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ N ≥ 1, ∃ τ : ℕ → ℝ,
      (∀ n, OlderFirstHit Z T (N+n) (ε*olderLogEnvelope (Z 0) (N+n)) (τ n)) ∧
      (∀ n, τ n < τ (n+1)) ∧
      Tendsto (olderLogEnvelope (Z 0)) atTop atTop ∧
      Monotone (fun n => olderLogEnvelope (Z 0) (N+n)) ∧
      ∀ n, 2*Real.sqrt μ*(ε*olderLogEnvelope (Z 0) (N+(n+2))-(T+1))-(2*π+1) ≤
        ∫ t in τ (n+1)..τ (n+2), |Z t (N+n)| := by
  let δ : ℝ := 1/(4*(1+T))
  have hden : 0 < 4*(1+T) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    apply (div_lt_iff₀ hden).2
    linarith
  have hδT : T*δ < 1/4 := by
    dsimp [δ]
    rw [show T*(1/(4*(1+T))) = T/(4*(1+T)) by ring]
    apply (div_lt_iff₀ hden).2
    linarith
  obtain ⟨N,hN,τ,hLarge,hτ,horder,hsmall,hmono,hlim⟩ :=
    older_variable_hits hμ hμ1 hT hε hε1 hZ hunbd hδ (hδT.trans (by norm_num)) (T+1)
  refine ⟨N,hN,τ,hτ,horder,hlim,hmono,fun n => ?_⟩
  let k := N+n-1
  have hk₁ : k+1=N+n := by dsimp [k]; omega
  have hk₂ : k+2=N+(n+1) := by omega
  have hk₃ : k+3=N+(n+2) := by omega
  have hk₄ : k+4=N+(n+3) := by omega
  let H := ε*olderLogEnvelope (Z 0) (N+(n+1))
  let J := ε*olderLogEnvelope (Z 0) (N+(n+2))
  let Q := ε*olderLogEnvelope (Z 0) (N+(n+3))
  have hu : negPart (Z 0) (k+3)*Real.exp H ≤ δ := by
    rw [hk₃]
    exact hsmall (n+1) (n+2) (by omega)
  let η := negPart (Z 0) (k+4)*Real.exp J
  have hη : η ≤ δ := by
    dsimp [η]
    rw [hk₄]
    exact hsmall (n+2) (n+3) (by omega)
  have hη0 : 0 ≤ η := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hηsq : η^2 ≤ η := by nlinarith [mul_nonneg hη0 (sub_nonneg.mpr (hη.trans hδ1.le))]
  have hdt : 0 ≤ τ (n+2)-τ (n+1) := sub_nonneg.mpr (horder (n+1)).le
  have hdtT : τ (n+2)-τ (n+1) ≤ T := by linarith [(hτ (n+1)).1.1,(hτ (n+2)).1.2]
  have herr : μ*η^2*(τ (n+2)-τ (n+1)) < 1/4 := calc
    _ ≤ η^2*(τ (n+2)-τ (n+1)) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hμ1
    _ ≤ η*T := mul_le_mul hηsq hdtT hdt hη0
    _ ≤ T*δ := by rw [mul_comm η T]; exact mul_le_mul_of_nonneg_left hη hT.le
    _ < _ := hδT
  have hU := mul_le_mul_of_nonneg_left hu hT.le
  have hJ : T+1 < J := hLarge (n+2)
  have hCharge := older_charge_three_hits hμ hZ k
    (H := H) (J := J) (Q := Q)
    (by rw [hk₂]; exact hτ (n+1)) (by rw [hk₃]; exact hτ (n+2))
    (by rw [hk₄]; exact hτ (n+3))
    (by linarith) (horder (n+1)) (horder (n+2))
    (hu.trans_lt hδ1)
    (by linarith [hU.trans hδT.le])
    (herr.trans (by norm_num))
  rw [hk₁] at hCharge
  change 2*Real.sqrt μ*(J-T*negPart (Z 0) (k+3)*Real.exp H-(τ (n+2)-τ (n+1)))-2*π-
    2*μ*η^2*(τ (n+2)-τ (n+1)) ≤ ∫ t in τ (n+1)..τ (n+2), |Z t (N+n)| at hCharge
  have hinner : J-(T+1) ≤ J-T*negPart (Z 0) (k+3)*Real.exp H-(τ (n+2)-τ (n+1)) := by
    linarith [hU.trans hδT.le]
  have hmul := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2*Real.sqrt μ by positivity)
  change 2*Real.sqrt μ*(J-(T+1))-(2*π+1) ≤ ∫ t in τ (n+1)..τ (n+2), |Z t (N+n)|
  linarith only [hCharge,hmul,herr]

/-- Add the own-shell threshold and the forced older-shell activity on
disjoint proper intervals. This is the finite quantitative lower bound
behind the asymptotic coefficient `1+2√μ`. -/
theorem older_disjoint_charge_of_unbounded {μ T ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hε : 0 < ε) (hε1 : ε < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ N : ℕ, Tendsto (olderLogEnvelope (Z 0)) atTop atTop ∧
      ∀ k ≥ N, ∃ t ∈ Ico 0 T,
        (1+2*Real.sqrt μ)*ε*olderLogEnvelope (Z 0) k -
          (2*Real.sqrt μ*(T+1)+2*π+1) ≤ ∫ s in 0..t, |Z s k| := by
  obtain ⟨N,_,τ,hτ,hord,hlim,hmono,hcharge⟩ :=
    older_variable_window_charge_of_unbounded hμ hμ1 hT hε hε1 hZ hunbd
  refine ⟨N,hlim,fun k hk => ?_⟩
  let n := k-N
  have he : N+n=k := by dsimp [n]; omega
  rw [← he]
  have hA := (hτ n).1.1
  have hB : τ n ≤ τ (n+1) := (hord n).le
  have hC : τ (n+1) ≤ τ (n+2) := (hord (n+1)).le
  let f : ℝ → ℝ := fun s => |Z s (N+n)|
  have hZc : ContinuousOn Z (Icc 0 (τ (n+2))) := fun t ht =>
    (older_lift_onClosed hZ (hτ (n+2)).1.2 t ht).continuousWithinAt
  have hf : ContinuousOn f (Icc 0 (τ (n+2))) :=
    ((coord (N+n)).continuous.comp_continuousOn hZc).abs
  have hInt0 : IntervalIntegrable f MeasureTheory.volume 0 (τ n) :=
    (hf.mono (by rw [uIcc_of_le hA]; exact Icc_subset_Icc_right (hB.trans hC))).intervalIntegrable
  have hInt1 : IntervalIntegrable f MeasureTheory.volume (τ n) (τ (n+1)) :=
    (hf.mono (by rw [uIcc_of_le hB]; exact Icc_subset_Icc hA hC)).intervalIntegrable
  have hInt2 : IntervalIntegrable f MeasureTheory.volume (τ (n+1)) (τ (n+2)) :=
    (hf.mono (by rw [uIcc_of_le hC]; exact Icc_subset_Icc (hA.trans hB) le_rfl)).intervalIntegrable
  have hp : (0:ℝ) ≤ ∫ s in τ n..τ (n+1), f s :=
    intervalIntegral.integral_nonneg hB (fun s _ => abs_nonneg (Z s (N+n)))
  have hs₁ := intervalIntegral.integral_add_adjacent_intervals hInt0 hInt1
  have hs₂ := intervalIntegral.integral_add_adjacent_intervals (hInt0.trans hInt1) hInt2
  have hSep : (∫ s in 0..τ n, f s) + (∫ s in τ (n+1)..τ (n+2), f s) ≤
      ∫ s in 0..τ (n+2), f s := by linarith
  have hNeg : IntervalIntegrable (fun s => negPart (Z s) (N+n)) MeasureTheory.volume 0 (τ n) :=
    ((older_lift_negative_cont hZc (N+n)).mono
      (by rw [uIcc_of_le hA]; exact Icc_subset_Icc_right (hB.trans hC))).intervalIntegrable
  have hMono := intervalIntegral.integral_mono_on hA hNeg hInt0
    (fun s _ => max_le (neg_le_abs (Z s (N+n))) (abs_nonneg (Z s (N+n))))
  change negExposure Z (N+n) (τ n) ≤ (∫ s in 0..τ n, f s) at hMono
  rw [(hτ n).2.1] at hMono
  have hh := hcharge n
  change 2*Real.sqrt μ*(ε*olderLogEnvelope (Z 0) (N+(n+2))-(T+1))-(2*π+1) ≤
    ∫ s in τ (n+1)..τ (n+2), f s at hh
  have hL := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hmono (show n ≤ n+2 by omega)) hε.le)
    (show 0 ≤ 2*Real.sqrt μ by positivity)
  refine ⟨τ (n+2),(hτ (n+2)).1,?_⟩
  change (1+2*Real.sqrt μ)*ε*olderLogEnvelope (Z 0) (N+n) -
    (2*Real.sqrt μ*(T+1)+2*π+1) ≤ ∫ s in 0..τ (n+2), f s
  linarith only [hSep,hMono,hh,hL]

/-- For every coefficient strictly below `1+2√μ`, every sufficiently high
shell has a proper time where its absolute exposure is at least that
coefficient times the initial logarithmic envelope. No hypothesis on
the sign of the active intermediate shell is imposed. -/
theorem older_absolute_exposure_eventually_of_unbounded {μ T C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) (hC : C < 1+2*Real.sqrt μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ t ∈ Ico 0 T,
      C*olderLogEnvelope (Z 0) k ≤ ∫ s in 0..t, |Z s k| := by
  let D := 1+2*Real.sqrt μ
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨ε,hε,hε1⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num)
    ((div_lt_one hD).mpr hC))
  have hε0 : 0 < ε := (le_max_left _ _).trans_lt hε
  have hCD : C < D*ε := by
    have hh := (div_lt_iff₀ hD).mp ((le_max_right _ _).trans_lt hε)
    nlinarith only [hh]
  let E := 2*Real.sqrt μ*(T+1)+2*π+1
  obtain ⟨N,hlim,hbound⟩ := older_disjoint_charge_of_unbounded hμ hμ1 hT hε0 hε1 hZ hunbd
  have hh : 0 < D*ε-C := sub_pos.mpr hCD
  obtain ⟨M,hM⟩ := eventually_atTop.1 (tendsto_atTop.1 hlim (E/(D*ε-C)))
  refine eventually_atTop.2 ⟨max N M,fun k hk => ?_⟩
  obtain ⟨t,ht,hI⟩ := hbound k ((le_max_left _ _).trans hk)
  have hconverted := (div_le_iff₀ hh).mp (hM k ((le_max_right _ _).trans hk))
  refine ⟨t,ht,le_trans ?_ hI⟩
  change C*olderLogEnvelope (Z 0) k ≤ D*ε*olderLogEnvelope (Z 0) k-E
  nlinarith only [hconverted]

end Obukhov

