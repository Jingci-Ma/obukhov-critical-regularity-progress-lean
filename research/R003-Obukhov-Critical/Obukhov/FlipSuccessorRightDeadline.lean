import Obukhov.FlipSuccessorFirstHit
import Obukhov.PostflipAngleBalance
import Obukhov.FrozenAheadFlux

open Set Filter MeasureTheory
open scoped Real Topology InnerProductSpace
noncomputable section
namespace Obukhov

/-- In the right-selected sign quadrant, the successor's forcing contribution
to the angle is paid for by the growth of the deeper suffix. -/
theorem right_flip_angle_le_deeper_growth {μ a b L : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    (hL : 0 < L) {x y A z D : ℝ → ℝ}
    (hA : ContinuousOn A (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hx : ∀ t ∈ Icc a b, 0 ≤ x t) (hy : ∀ t ∈ Icc a b, 0 < y t)
    (hA0 : ∀ t ∈ Icc a b, 0 ≤ A t) (hyl : ∀ t ∈ Icc a b, L ≤ (y t)^2)
    (hxd : ∀ t ∈ Icc a b, HasDerivWithinAt x (μ*(y t)^2-A t*x t) (Icc a b) t)
    (hyd : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(μ*(z t)^2)-x t*y t) (Icc a b) t)
    (hDd : ∀ t ∈ Icc a b, HasDerivWithinAt D (2*μ*y t*(z t)^2) (Icc a b) t) :
    let r := Real.sqrt μ
    Real.arctan (x b/(r*y b))-Real.arctan (x a/(r*y a)) ≤
      r*(∫ t in a..b, y t) + (D b-D a)/(4*L) := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  let φ := fun t => Real.arctan (x t/(r*y t))
  let Q := fun t => (x t)^2+(r*y t)^2
  let g := fun t => r*y t-postflipMix r (x t) (y t)*A t+postflipLeak μ r (x t) (y t) (z t)
  let d := fun t => 2*μ*y t*(z t)^2
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hxd t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hyd t ht).continuousWithinAt
  have hDc : ContinuousOn D (Icc a b) := fun t ht => (hDd t ht).continuousWithinAt
  have hQc : ContinuousOn Q (Icc a b) := (hxc.pow 2).add ((continuousOn_const.mul hyc).pow 2)
  have hQp (t : ℝ) (ht : t ∈ Icc a b) : 0 < Q t := by
    dsimp [Q]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hr (hy t ht)))
  have hφc : ContinuousOn φ (Icc a b) := Real.continuous_arctan.comp_continuousOn
    (hxc.div (continuousOn_const.mul hyc) (fun t ht => (mul_pos hr (hy t ht)).ne'))
  have hmix : ContinuousOn (fun t => postflipMix r (x t) (y t)) (Icc a b) :=
    ((continuousOn_const.mul hxc).mul hyc).div hQc (fun t ht => (hQp t ht).ne')
  have hleak : ContinuousOn (fun t => postflipLeak μ r (x t) (y t) (z t)) (Icc a b) :=
    ((continuousOn_const.mul hxc).mul (hz.pow 2)).div hQc (fun t ht => (hQp t ht).ne')
  have hgc : ContinuousOn g (Icc a b) := ((continuousOn_const.mul hyc).sub (hmix.mul hA)).add hleak
  have hdc : ContinuousOn d (Icc a b) := (continuousOn_const.mul hyc).mul (hz.pow 2)
  have Hφ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hφc
    (f' := g) (fun t ht => (postflip_angle_deriv hμ (hy t (Ioo_subset_Icc_self ht))
      (hxd t (Ioo_subset_Icc_self ht)) (hyd t (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) (hgc.intervalIntegrable_of_Icc hab)
  have HD := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hDc
    (f' := d) (fun t ht => (hDd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) (hdc.intervalIntegrable_of_Icc hab)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      g t ≤ r*y t+(4*L)⁻¹*d t := by
    have hy0 := hy t ht
    have hQ0 := hQp t ht
    have hC0 : 0 ≤ μ*(z t)^2 := by positivity
    have hprod : 2*(x t)*(r*y t) ≤ Q t := by
      dsimp [Q]
      nlinarith only [sq_nonneg (x t-r*y t)]
    have ha' : r*x t/Q t ≤ 1/(2*y t) := by
      apply (div_le_div_iff₀ hQ0 (mul_pos (by norm_num) hy0)).2
      linarith only [hprod]
    have hB : postflipLeak μ r (x t) (y t) (z t) ≤ μ*(z t)^2/(2*y t) := by
      calc
        _ = (μ*(z t)^2)*(r*x t/Q t) := by unfold postflipLeak Q; ring
        _ ≤ (μ*(z t)^2)*(1/(2*y t)) := mul_le_mul_of_nonneg_left ha' hC0
        _ = _ := by ring
    have hbound : μ*(z t)^2/(2*y t) ≤ (4*L)⁻¹*d t := by
      rw [inv_mul_eq_div]
      apply (div_le_div_iff₀ (mul_pos (by norm_num) hy0) (mul_pos (by norm_num) hL)).2
      have hh := mul_le_mul_of_nonneg_left (hyl t ht) (show 0 ≤ 4*(μ*(z t)^2) by positivity)
      dsimp [d]
      nlinarith only [hh]
    have hm0 : 0 ≤ postflipMix r (x t) (y t) := by
      unfold postflipMix
      exact div_nonneg (mul_nonneg (mul_nonneg hr.le (hx t ht)) hy0.le) hQ0.le
    dsimp [g]
    linarith only [hB.trans hbound,mul_nonneg hm0 (hA0 t ht)]
  have hw : ContinuousOn (fun t => r*y t) (Icc a b) := continuousOn_const.mul hyc
  have hD' : ContinuousOn (fun t => (4*L)⁻¹*d t) (Icc a b) := continuousOn_const.mul hdc
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    (hgc.intervalIntegrable_of_Icc hab) ((hw.add hD').intervalIntegrable_of_Icc hab) hpoint
  rw [intervalIntegral.integral_add (hw.intervalIntegrable_of_Icc hab)
    (hD'.intervalIntegrable_of_Icc hab),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,Hφ,HD,inv_mul_eq_div] at hi
  exact hi


/-- Scalar right-flip dichotomy. If the deeper suffix stays sufficiently
cold, a positive lobe of charge greater than two forces unit negative
exposure of the immediate successor before the window is over. -/
theorem right_flip_successor_exposure_of_cold {μ a b δ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hab : a ≤ b)
    (hδe : δ < Real.exp (-4*Real.sqrt μ))
    (hδangle : Real.sqrt μ + δ/(4*(Real.exp (-4*Real.sqrt μ)-δ)) < Real.arctan 2)
    {x y A z D : ℝ → ℝ}
    (hA : ContinuousOn A (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hx : ∀ t ∈ Icc a b, 0 ≤ x t) (hA0 : ∀ t ∈ Icc a b, 0 ≤ A t)
    (hD0 : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hxd : ∀ t ∈ Icc a b, HasDerivWithinAt x (μ*(y t)^2-A t*x t) (Icc a b) t)
    (hyd : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(μ*(z t)^2)-x t*y t) (Icc a b) t)
    (hDd : ∀ t ∈ Icc a b, HasDerivWithinAt D (2*μ*y t*(z t)^2) (Icc a b) t)
    (hxa : x a = 0) (hya : 0 < y a)
    (hcharge : 2 < ∫ t in a..b, x t)
    (hcold : ∀ t ∈ Icc a b, D t ≤ δ*((y a)^2+D a)) :
    1 < ∫ t in a..b, max (y t) 0 := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r ≤ 1 := by dsimp [r]; simpa using Real.sqrt_le_sqrt hμ1
  have haa : a ∈ Icc a b := ⟨le_rfl,hab⟩
  let M := (y a)^2+D a
  let L := M*(Real.exp (-4*r)-δ)
  have hM : 0 < M := add_pos_of_pos_of_nonneg (sq_pos_of_pos hya) (hD0 a haa)
  have hL : 0 < L := mul_pos hM (sub_pos.mpr hδe)
  let P := fun t => x t-2*r*y t
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hxd t ht).continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hyd t ht).continuousWithinAt
  have hPc : ContinuousOn P (Icc a b) := hxc.sub (continuousOn_const.mul hyc)
  have hPa : P a < 0 := by dsimp [P]; rw [hxa]; linarith only [mul_pos (by positivity : 0 < 2*r) hya]
  have hmax : ContinuousOn (fun t => max (y t) 0) (Icc a b) :=
    (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn hyc
  by_contra! hbad
  have hex : ∃ t ∈ Icc a b, 0 < P t := by
    by_contra! hn
    have hh := intervalIntegral.integral_mono_on (μ := volume) hab
      (hxc.intervalIntegrable_of_Icc hab) ((continuousOn_const.mul hmax).intervalIntegrable_of_Icc hab)
      (fun t ht => (sub_nonpos.mp (hn t ht)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity : 0 ≤ 2*r)))
    rw [intervalIntegral.integral_const_mul] at hh
    have hi := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2*r by positivity)
    linarith only [hh,hi,hr1,hcharge]
  obtain ⟨b',hb',hPb'⟩ := hex
  let S := Icc a b ∩ P ⁻¹' ({0}:Set ℝ)
  have hs0 : S.Nonempty := by
    obtain ⟨t,ht,hPt⟩ := (intermediate_value_Icc hb'.1
      (hPc.mono (Icc_subset_Icc_right hb'.2))) ⟨hPa.le,hPb'.le⟩
    exact ⟨t,⟨ht.1,ht.2.trans hb'.2⟩,hPt⟩
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hPc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨τ,hτ,hleast⟩ := hSc.exists_isLeast hs0
  have hτab : τ ∈ Icc a b := hτ.1
  have hτP : P τ = 0 := hτ.2
  have hP (t : ℝ) (ht : t ∈ Icc a τ) : P t ≤ 0 := by
    by_contra! hh
    have hlt := lt_of_le_of_ne ht.2 (by intro he; rw [he,hτP] at hh; exact (lt_irrefl _ hh))
    obtain ⟨s,hs,hsP⟩ := (intermediate_value_Icc ht.1
      (hPc.mono (Icc_subset_Icc_right (ht.2.trans hτab.2)))) ⟨hPa.le,hh.le⟩
    exact (not_lt_of_ge (hleast ⟨⟨hs.1,hs.2.trans (ht.2.trans hτab.2)⟩,hsP⟩)) (hs.2.trans_lt hlt)
  have hsub : Icc a τ ⊆ Icc a b := Icc_subset_Icc_right hτab.2
  have hy0 (t : ℝ) (ht : t ∈ Icc a τ) : 0 ≤ y t := by
    exact nonneg_of_mul_nonneg_right ((hx t (hsub ht)).trans (sub_nonpos.mp (hP t ht)))
      (show 0 < 2*r by positivity)
  let E := fun t => (y t)^2+D t
  have hEd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt E (-2*x t*(y t)^2) (Icc a b) t := by
    convert ((hyd t ht).pow 2).add (hDd t ht) using 1
    ring
  let c := fun t => -2*x (projIcc a b hab t)
  have hcc : Continuous c := continuous_const.mul
    (hxc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc a b hab t).2))
  have hcEq (t : ℝ) (ht : t ∈ Icc a b) : c t = -2*x t := by simp [c,projIcc_of_mem hab ht]
  have hgr := le_mul_exp_integral_Icc (a := a) (T := τ) (y := fun t => -E t)
    (y' := fun t => 2*x t*(y t)^2) hcc
    (fun t ht => ((hEd t (hsub ht)).neg.mono hsub).continuousWithinAt)
    (fun t ht => by
      have hd := (hEd t (hsub (Ico_subset_Icc_self ht))).neg
      have hj := hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem
        (show t ∈ Ico a b from ⟨ht.1,ht.2.trans_le hτab.2⟩))
      convert hj using 1
      ring)
    (fun t ht => by
      have hb' := hsub (Ico_subset_Icc_self ht)
      rw [hcEq t hb']
      dsimp [E]
      nlinarith only [mul_nonneg (hx t hb') (hD0 t hb')])
  have hEl (t : ℝ) (ht : t ∈ Icc a τ) : M*Real.exp (-4*r) ≤ E t := by
    have ht' := hsub ht
    have hst : Icc a t ⊆ Icc a τ := Icc_subset_Icc_right ht.2
    have hxt := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((hxc.mono (hsub.trans' hst)).intervalIntegrable_of_Icc ht.1)
      ((continuousOn_const.mul (hmax.mono (hsub.trans' hst))).intervalIntegrable_of_Icc ht.1)
      (fun u hu => (sub_nonpos.mp (hP u (hst hu))).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity : 0 ≤ 2*r)))
    rw [intervalIntegral.integral_const_mul] at hxt
    have hm := intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht'.2
      (Eventually.of_forall fun _ => le_max_right _ _) (hmax.intervalIntegrable_of_Icc hab)
    have hxl : (∫ u in a..t, x u) ≤ 2*r :=
      hxt.trans ((mul_le_mul_of_nonneg_left (hm.trans hbad) (by positivity)).trans_eq (mul_one _))
    have hci : (∫ u in a..t,c u) = -2*(∫ u in a..t,x u) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun u hu => by
        rw [uIcc_of_le ht.1] at hu
        exact hcEq u ((hsub.trans' hst) hu))
    have hge := hgr t ht
    rw [hci] at hge
    have hemp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -4*r ≤ -2*(∫ u in a..t,x u) by linarith only [hxl])) hM.le
    change -E t ≤ -M*Real.exp _ at hge
    linarith only [hemp,hge]
  have hyl (t : ℝ) (ht : t ∈ Icc a τ) : L ≤ (y t)^2 := by
    have hd := hcold t (hsub ht)
    dsimp [L]
    change D t ≤ δ*M at hd
    have hh := hEl t ht
    dsimp [E] at hh
    linarith only [hd,hh]
  have hyp (t : ℝ) (ht : t ∈ Icc a τ) : 0 < y t := by
    by_contra! hh
    have he := le_antisymm hh (hy0 t ht)
    linarith only [hL,show L ≤ 0 by simpa [he] using hyl t ht]
  have hangle := right_flip_angle_le_deeper_growth hμ hτab.1 hL
    (hA.mono hsub) (hz.mono hsub) (fun t ht => hx t (hsub ht)) hyp
    (fun t ht => hA0 t (hsub ht)) hyl
    (fun t ht => (hxd t (hsub ht)).mono hsub) (fun t ht => (hyd t (hsub ht)).mono hsub)
    (fun t ht => (hDd t (hsub ht)).mono hsub)
  have hratio : x τ/(r*y τ) = 2 := (div_eq_iff (mul_pos hr (hyp _ ⟨hτab.1,le_rfl⟩)).ne').2
    (by dsimp [P] at hτP; linarith only [hτP])
  change Real.arctan (x τ/(r*y τ))-Real.arctan (x a/(r*y a)) ≤ _ at hangle
  rw [hratio,hxa,zero_div,Real.arctan_zero,sub_zero] at hangle
  have hInt : (∫ t in a..τ, y t) ≤ 1 := by
    rw [show (∫ t in a..τ, y t) = ∫ t in a..τ, max (y t) 0 from
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hτab.1] at ht
        exact (max_eq_left (hy0 t ht)).symm)]
    exact (intervalIntegral.integral_mono_interval (μ := volume) le_rfl hτab.1 hτab.2
      (Eventually.of_forall fun _ => le_max_right _ _) (hmax.intervalIntegrable_of_Icc hab)).trans hbad
  have hterm : (D τ-D a)/(4*L) ≤ δ/(4*(Real.exp (-4*r)-δ)) := by
    have hcap : D τ-D a ≤ δ*M := (sub_le_self _ (hD0 a haa)).trans (hcold _ hτab)
    apply ((div_le_div_of_nonneg_right hcap (show 0 ≤ 4*L by positivity)).trans_eq ?_)
    dsimp [L]
    field_simp [hM.ne',(sub_ne_zero.mpr (ne_of_gt hδe))]
  change r+(δ/(4*(Real.exp (-4*r)-δ))) < Real.arctan 2 at hδangle
  exact (not_lt_of_ge (hangle.trans (add_le_add
    ((mul_le_mul_of_nonneg_left hInt hr.le).trans_eq (mul_one _)) hterm))) hδangle


private lemma rightFrozen_summable {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (v : L2) : Summable fun n : ℕ => μ^n*(v (j+n))^2 := by
  have hs : Summable fun n : ℕ => (v (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq v)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hμ0 hμ1)

theorem rightFrozen_split {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) (v : L2) :
    frozenTailEnergy μ j v = (v j)^2+μ*frozenTailEnergy μ (j+1) v := by
  have hh := (rightFrozen_summable hμ0 hμ1 j v).tsum_eq_zero_add
  unfold frozenTailEnergy
  rw [← tsum_mul_left]
  simp only [pow_zero,one_mul,Nat.add_zero] at hh
  rw [hh]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ']
  rw [show j+(n+1) = j+1+n by omega]
  ring

private lemma rightFlip_trajectory_closed {μ T a b : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ha : 0 ≤ a) (hb : b < T)
    (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
  (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono (fun _ h => ⟨ha.trans h.1,h.2.trans_lt hb⟩)

private lemma rightFlip_sign {μ T a b : ℝ} (hμ : 0 ≤ μ) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < T) (k : ℕ) (hk : 0 ≤ Z a (k+2)) : 0 ≤ Z b (k+2) :=
  neg_nonpos.mp ((ahead_le hμ hab (rightFlip_trajectory_closed hZ ha hb) k).trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (Real.exp_nonneg _)))

/-- On a right-selected charged lobe of a proper trajectory, a cold deeper
suffix forces unit negative exposure at the immediate successor. -/
theorem right_flip_cold_lobe_forces_successor_exposure {μ T σ b δ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hσ0 : 0 ≤ σ) (hσb : σ ≤ b) (hb : b < T)
    (hδe : δ < Real.exp (-4*Real.sqrt μ))
    (hδangle : Real.sqrt μ + δ/(4*(Real.exp (-4*Real.sqrt μ)-δ)) < Real.arctan 2)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (k : ℕ)
    (hzero : Z σ (k+3) = 0) (hprev : 0 ≤ Z σ (k+2))
    (hnext : Z σ (k+4) < 0) (hcharge : 2 < ∫ t in σ..b, Z t (k+3))
    (hcold : ∀ t ∈ Icc σ b, μ*frozenTailEnergy μ (k+5) (Z t) ≤
      δ*frozenTailEnergy μ (k+4) (Z σ)) :
    1 < ∫ t in σ..b, negPart (Z t) (k+4) := by
  let D := fun t => μ*frozenTailEnergy μ (k+5) (Z t)
  have hc : ContinuousOn Z (Icc σ b) := fun t ht =>
    (rightFlip_trajectory_closed hZ hσ0 hb t ht).continuousWithinAt
  let Y := clampPath hσb Z
  have hY := continuous_clampPath hσb hc
  let f := fun t => 2*μ*(-Y t (k+4))*(Y t (k+5))^2
  have hf : Continuous f := (continuous_const.mul ((coord (k+4)).continuous.comp hY).neg).mul
    (((coord (k+5)).continuous.comp hY).pow 2)
  have hE (t : ℝ) (ht : t ∈ Icc σ b) : D t = D σ + ∫ a in σ..t, f a := by
    have hh := frozenTailEnergy_sub_eq_integral hμ.le hμ1 hZ hσ0 ht.1 (ht.2.trans_lt hb) (k+4)
    have hh' := congrArg (μ*·) hh
    dsimp only at hh'
    rw [mul_sub, ←intervalIntegral.integral_const_mul] at hh' 
    have hEq : (∫ a in σ..t, μ*(-2*(Z a (k+4)*(Z a (k+5))^2))) = ∫ a in σ..t, f a := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le ht.1] at ha
      dsimp [f,Y]
      rw [clampPath_of_mem hσb Z ⟨ha.1,ha.2.trans ht.2⟩]
      ring
    rw [hEq] at hh'
    dsimp [D]
    linarith only [hh']
  have hDd (t : ℝ) (ht : t ∈ Icc σ b) :
      HasDerivWithinAt D (2*μ*(-Z t (k+4))*(Z t (k+5))^2) (Icc σ b) t := by
    have hh := (((hf.integral_hasStrictDerivAt σ t).hasDerivAt).const_add (D σ)).hasDerivWithinAt (s := Icc σ b)
    have h' := hh.congr (fun u hu => hE u hu) (hE t ht)
    simpa only [f,Y,clampPath_of_mem hσb Z ht] using h'
  have hxx (t : ℝ) (ht : t ∈ Icc σ b) : 0 ≤ Z t (k+3) := by
    have h := rightFlip_sign hμ.le hZ hσ0 ht.1 (ht.2.trans_lt hb) (k+1) (by
      simpa only [Nat.add_assoc] using hzero.ge)
    simpa only [Nat.add_assoc] using h
  have H := right_flip_successor_exposure_of_cold hμ hμ1 hσb hδe hδangle
    (x := fun t => Z t (k+3)) (y := fun t => -Z t (k+4))
    (A := fun t => Z t (k+2)) (z := fun t => Z t (k+5)) (D := D)
    ((coord (k+2)).continuous.comp_continuousOn hc) ((coord (k+5)).continuous.comp_continuousOn hc)
    hxx
    (fun t ht => rightFlip_sign hμ.le hZ hσ0 ht.1 (ht.2.trans_lt hb) k hprev)
    (fun _ _ => mul_nonneg hμ.le (tsum_nonneg fun _ => by positivity))
    (fun t ht => by
      have hh := hasDerivWithinAt_coord (rightFlip_trajectory_closed hZ hσ0 hb t ht) (k+3)
      simpa only [F_apply,prev_succ,neg_sq] using hh)
    (fun t ht => by
      have hh := (hasDerivWithinAt_coord (rightFlip_trajectory_closed hZ hσ0 hb t ht) (k+4)).neg
      rw [F_apply,prev_succ] at hh
      convert hh using 1
      ring)
    hDd hzero (neg_pos.mpr hnext) hcharge
    (fun t ht => by
      change μ*frozenTailEnergy μ (k+5) (Z t) ≤ δ*((-Z σ (k+4))^2+D σ)
      rw [neg_sq, ← rightFrozen_split hμ.le hμ1 (k+4)]
      exact hcold t ht)
  exact H


/-- If the unheated deeper suffix is sufficiently small at the initial
anchor, the actual unit successor first hit is before the right boundary
of any right-selected charged flip. -/
theorem right_flip_forces_successor_firstHit_before_end {μ T σ b β δ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hσ0 : 0 ≤ σ) (hσb : σ ≤ b) (hb : b < T)
    (hδe : δ < Real.exp (-4*Real.sqrt μ))
    (hδangle : Real.sqrt μ + δ/(4*(Real.exp (-4*Real.sqrt μ)-δ)) < Real.arctan 2)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (k : ℕ)
    (hzero : Z σ (k+3) = 0) (hprev : 0 ≤ Z σ (k+2))
    (hcharge : 2 < ∫ t in σ..b, Z t (k+3))
    (hsmall : μ*(frozenTailEnergy μ (k+5) (Z 0)*Real.exp 2) ≤
      δ*frozenTailEnergy μ (k+4) (Z σ))
    (hfirst : FirstExposureHit Z T (k+4) β) :
    β < b := by
  by_contra! hβ
  have hσb' : σ < b := lt_of_le_of_ne hσb (by
    intro he
    rw [he,intervalIntegral.integral_same] at hcharge
    norm_num at hcharge)
  let f := fun t => negPart (Z t) (k+4)
  have hZc : ContinuousOn Z (Icc 0 β) := fun t ht =>
    (rightFlip_trajectory_closed hZ le_rfl hfirst.1.2 t ht).continuousWithinAt
  have hf : ContinuousOn f (Icc 0 β) :=
    (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn
      (((coord (k+4)).continuous.comp_continuousOn hZc).neg)
  have Hβ : (∫ t in 0..β, f t) = 1 := hfirst.2.1
  have Hle (t : ℝ) (ht : t ∈ Icc 0 β) : negExposure Z (k+4) t ≤ 1 := by
    rcases eq_or_lt_of_le ht.2 with he|he
    · rw [he,hfirst.2.1]
    · exact (hfirst.2.2 t ⟨ht.1,he⟩).le
  have hn : Z σ (k+4) < 0 := by
    by_contra! hnon
    have hB : (∫ t in σ..β, f t) = 0 := by
      rw [← intervalIntegral.integral_zero]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (hσb.trans hβ)] at ht
      have hh := rightFlip_sign hμ.le hZ hσ0 ht.1 (ht.2.trans_lt hfirst.1.2) (k+2)
        (by simpa only [Nat.add_assoc] using hnon)
      have hh' : 0 ≤ Z t (k+4) := by simpa only [Nat.add_assoc] using hh
      exact max_eq_right (neg_nonpos.mpr hh')
    have h01 := (hf.mono (Icc_subset_Icc_right (hσb.trans hβ))).intervalIntegrable_of_Icc
      (μ := volume) hσ0
    have h12 := (hf.mono (Icc_subset_Icc_left hσ0)).intervalIntegrable_of_Icc
      (μ := volume) (hσb.trans hβ)
    have hsum := intervalIntegral.integral_add_adjacent_intervals h01 h12
    rw [hB,add_zero,Hβ] at hsum
    exact (ne_of_lt (hfirst.2.2 σ ⟨hσ0,hσb'.trans_le hβ⟩)) hsum
  have hcold (t : ℝ) (ht : t ∈ Icc σ b) :
      μ*frozenTailEnergy μ (k+5) (Z t) ≤ δ*frozenTailEnergy μ (k+4) (Z σ) := by
    have htes := frozenTailEnergy_le_exposure hμ.le hμ1 hZ
      ⟨hσ0.trans ht.1,ht.2.trans_lt hb⟩ (k+4)
    have H := Hle t ⟨hσ0.trans ht.1,ht.2.trans hβ⟩
    have hfac : Real.exp (2*negExposure Z (k+4) t) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith only [H])
    have h0 : 0 ≤ frozenTailEnergy μ (k+5) (Z 0) := tsum_nonneg (fun _ => by positivity)
    exact (mul_le_mul_of_nonneg_left (htes.trans (mul_le_mul_of_nonneg_left hfac h0))
      hμ.le).trans hsmall
  have hhot := right_flip_cold_lobe_forces_successor_exposure hμ hμ1 hσ0 hσb hb hδe hδangle
    hZ k hzero hprev hn hcharge hcold
  have hle := intervalIntegral.integral_mono_interval (μ := volume) hσ0 hσb hβ
    (Eventually.of_forall fun _ => le_max_right _ _) (hf.intervalIntegrable_of_Icc hfirst.1.1)
  change (∫ t in σ..b, f t) ≤ ∫ t in 0..β, f t at hle
  rw [Hβ] at hle
  exact (not_lt_of_ge hle) hhot


theorem exists_right_flip_cold_fraction {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.exp (-4*Real.sqrt μ) ∧
      Real.sqrt μ + δ/(4*(Real.exp (-4*Real.sqrt μ)-δ)) < Real.arctan 2 := by
  let r := Real.sqrt μ
  have hr : 0 ≤ r := (Real.sqrt_pos.mpr hμ).le
  have hr1 : r ≤ 1 := by dsimp [r]; simpa using Real.sqrt_le_sqrt hμ1
  have hhalf : Real.arctan ((2:ℝ)⁻¹) ≤ 1/2 := by
    have hh := (convex_Icc (0:ℝ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt) (C := 1)
      (fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity : 0 < 1+t^2)).2 (le_add_of_nonneg_right (sq_nonneg t)))
      ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩
    have hp : 0 ≤ Real.arctan (1/2) := Real.arctan_nonneg.mpr (by norm_num)
    rw [show (2:ℝ)⁻¹ = 1/2 by norm_num]
    rw [Real.norm_eq_abs,Real.arctan_zero,sub_zero,abs_of_nonneg hp] at hh
    norm_num at hh ⊢
    exact hh
  have hA : 1 < Real.arctan (2:ℝ) := by
    have hh := Real.arctan_inv_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith only [Real.pi_gt_three,hh,hhalf]
  let m := Real.arctan 2-r
  have hm : 0 < m := sub_pos.mpr (hr1.trans_lt hA)
  let κ := min m (1/2)
  have hκ : 0 < κ := lt_min hm (by norm_num)
  have hκ2 : κ ≤ 1/2 := min_le_right _ _
  have hκm : κ ≤ m := min_le_left _ _
  let e := Real.exp (-4*r)
  have he : 0 < e := Real.exp_pos _
  let δ := κ*e
  have hδe : δ < e := by
    have hh := mul_lt_mul_of_pos_right (show κ < 1 by linarith only [hκ2]) he
    simpa only [one_mul,δ] using hh
  refine ⟨δ,mul_pos hκ he,hδe,?_⟩
  change r+δ/(4*(e-δ)) < Real.arctan 2
  have hhalf' : δ ≤ e/2 := by
    have hh := mul_le_mul_of_nonneg_right hκ2 he.le
    dsimp [δ]
    linarith only [hh]
  have hratio : δ/(4*(e-δ)) ≤ κ/2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hδe))).2
    have hh := mul_le_mul_of_nonneg_left (show e ≤ 2*(e-δ) by linarith only [hhalf']) hκ.le
    change κ*e ≤ _
    linarith only [hh]
  linarith only [hratio,hκm,hm]

/-- For remote fixed-pressure right flips, the actual successor deadline no
longer needs an independently supplied coldness hypothesis: it follows from
the initial square-summable critical tail before the first hit. -/
theorem eventually_right_flip_forces_successor_firstHit_before_end {μ T γ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) :
    ∀ᶠ k : ℕ in atTop, ∀ {σ b β : ℝ}, 0 ≤ σ → σ ≤ b → b < T →
      Z σ (k+3) = 0 → 0 ≤ Z σ (k+2) → (2 < ∫ t in σ..b, Z t (k+3)) →
      γ ≤ frozenTailEnergy μ (k+4) (Z σ) →
      FirstExposureHit Z T (k+4) β → β < b := by
  obtain ⟨δ,hδ,hδe,hδangle⟩ := exists_right_flip_cold_fraction hμ hμ1
  let p := fun i : ℕ => (Z 0 i)^2
  have hp : Summable p := summable_sq (Z 0)
  have H := (tendsto_const_nhds (x := ∑' i, p i)).sub
    (hp.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 5))
  rw [sub_self] at H
  have htail : Tendsto (fun k => ∑' n, p (k+5+n)) atTop (𝓝 0) := by
    refine H.congr (fun k => ?_)
    have hs := hp.sum_add_tsum_nat_add (k+5)
    change (∑' i, p i) - (∑ i ∈ Finset.range (k+5), p i) = _
    rw [show (∑' n, p (k+5+n)) = ∑' n, p (n+(k+5)) by
      congr 1
      funext n
      rw [Nat.add_comm]]
    linarith only [hs]
  have hscaled : Tendsto (fun k => μ*((∑' n, p (k+5+n))*Real.exp 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (htail.mul_const (Real.exp 2)).const_mul μ
  filter_upwards [hscaled.eventually (Iio_mem_nhds (mul_pos hδ hγ))] with k hk
  intro σ b β hσ0 hσb hb hz hprev hcharge hpressure hfirst
  apply right_flip_forces_successor_firstHit_before_end hμ hμ1 hσ0 hσb hb
    hδe hδangle hZ k hz hprev hcharge _ hfirst
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (frozenTailEnergy_le_critical_tail hμ.le hμ1 (k+5) (Z 0)) (Real.exp_nonneg _)) hμ.le).trans
    (hk.le.trans (mul_le_mul_of_nonneg_left hpressure hδ.le))

end Obukhov
