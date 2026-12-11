import Obukhov.TerminalLateExposure
import Obukhov.FrozenAheadFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Integrated physical saturation bounds. -/
open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace Obukhov

/-- A nonnegative differentiable test weight with bounded rising variation
allows one to charge a forcing term to the derivative of a bounded older mode. -/
theorem saturation_test_weight_bound {S M B Q : ℝ}
    (hS : 0 ≤ S) (hM : 0 ≤ M) {v v' χ χ' f q b : ℝ → ℝ}
    (hv : ∀ t ∈ Icc 0 S, HasDerivWithinAt v (v' t) (Icc 0 S) t)
    (hχ : ∀ t ∈ Icc 0 S, HasDerivWithinAt χ (χ' t) (Icc 0 S) t)
    (hv' : ContinuousOn v' (Icc 0 S)) (hχ' : ContinuousOn χ' (Icc 0 S))
    (hf : ContinuousOn f (Icc 0 S)) (hq : ContinuousOn q (Icc 0 S))
    (hb : ContinuousOn b (Icc 0 S))
    (hvb : ∀ t ∈ Icc 0 S, |v t| ≤ M)
    (hχb : ∀ t ∈ Icc 0 S, χ t ∈ Icc 0 B)
    (hχq : ∀ t ∈ Icc 0 S, 0 ≤ q t ∧ χ' t ≤ q t)
    (hQ : (∫ t in 0..S, q t) ≤ Q)
    (hbound : ∀ t ∈ Icc 0 S, f t ≤ χ t*v' t+b t) :
    (∫ t in 0..S, f t) ≤ M*(3*B+2*Q) + ∫ t in 0..S,b t := by
  have hvc : ContinuousOn v (Icc 0 S) := fun t ht => (hv t ht).continuousWithinAt
  have hχc : ContinuousOn χ (Icc 0 S) := fun t ht => (hχ t ht).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS hχc
    (fun t (ht : t ∈ Ioo 0 S) =>
      (hχ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hχ'.intervalIntegrable_of_Icc hS)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (by simpa only [uIcc_of_le hS] using hχ) (by simpa only [uIcc_of_le hS] using hv)
    (hχ'.intervalIntegrable_of_Icc hS) (hv'.intervalIntegrable_of_Icc hS)
  have hfb := intervalIntegral.integral_mono_on (μ := volume) hS
    (hf.intervalIntegrable_of_Icc hS) (((hχc.mul hv').add hb).intervalIntegrable_of_Icc hS) hbound
  rw [intervalIntegral.integral_add ((hχc.mul hv').intervalIntegrable_of_Icc hS)
    (hb.intervalIntegrable_of_Icc hS), hp] at hfb
  have hh : (∫ t in 0..S, -(χ' t*v t)) ≤ ∫ t in 0..S, M*(2*q t-χ' t) := by
    apply intervalIntegral.integral_mono_on (μ := volume) hS
      ((hχ'.mul hvc).neg.intervalIntegrable_of_Icc hS)
      ((continuousOn_const.mul ((continuousOn_const.mul hq).sub hχ')).intervalIntegrable_of_Icc hS)
    intro t ht
    have ha : |χ' t| ≤ 2*q t-χ' t := by
      rw [abs_le]
      constructor <;> linarith [(hχq t ht).1,(hχq t ht).2]
    calc
      _ ≤ |χ' t*v t| := neg_le_abs _
      _ = |χ' t| * |v t| := abs_mul _ _
      _ ≤ _ := by
        simpa only [mul_comm M] using
          mul_le_mul ha (hvb t ht) (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((continuousOn_const.mul hq).intervalIntegrable_of_Icc hS)
      (hχ'.intervalIntegrable_of_Icc hS), intervalIntegral.integral_const_mul, hftc] at hh
  have hend (t : ℝ) (ht : t ∈ Icc 0 S) : |χ t*v t| ≤ B*M := by
    rw [abs_mul, abs_of_nonneg (hχb t ht).1]
    exact mul_le_mul (hχb t ht).2 (hvb t ht) (abs_nonneg _) ((hχb t ht).1.trans (hχb t ht).2)
  have h0 := neg_le_abs (χ 0*v 0)
  have h1 := le_abs_self (χ S*v S)
  have hQ' := mul_le_mul_of_nonneg_left hQ hM
  have hB0 := mul_nonneg hM (hχb 0 (left_mem_Icc.mpr hS)).1
  have hB1 := mul_le_mul_of_nonneg_left (hχb 0 (left_mem_Icc.mpr hS)).2 hM
  have hBS := mul_nonneg hM (hχb S (right_mem_Icc.mpr hS)).1
  nlinarith only [hfb,hh,h0,h1,hend 0 (left_mem_Icc.mpr hS),hend S (right_mem_Icc.mpr hS),
    hQ',hB0,hB1,hBS]

/-- Physical suffix energy and immediate edge flux. -/
theorem physical_suffix_flux_identity {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ) :
    μ^(k+1) * frozenTailEnergy μ (k+1) (Z v) -
      μ^(k+1) * frozenTailEnergy μ (k+1) (Z u) =
      ∫ t in u..v, 2*(-Z t k)*((Real.sqrt μ)^(k+1)*Z t (k+1))^2 := by
  rw [← mul_sub, frozenTailEnergy_sub_eq_integral hμ0 hμ1 hZ hu huv hv,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [mul_pow, ← pow_mul, Nat.mul_comm (k+1) 2, pow_mul, Real.sq_sqrt hμ0]
  ring

/-- One sign flip bounds both the incoming positive and absolute cubic fluxes. -/
theorem physical_suffix_flux_variation {μ T S : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hS : S ∈ Ico 0 T) (k : ℕ) :
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    let y := fun t => (Real.sqrt μ)^(k+3)*Z t (k+3)
    (∫ t in 0..S, 2*negPart (Z t) (k+2)*(y t)^2) ≤ M^2 ∧
      (∫ t in 0..S, |Z t (k+2)| *(y t)^2) ≤ M^2 := by
  intro M y
  let B := fun t => μ^(k+3)*frozenTailEnergy μ (k+3) (Z t)
  have hB (t : ℝ) (ht : t ∈ Icc 0 S) : B t ∈ Icc 0 (M^2) := by
    have h0 : 0 ≤ frozenTailEnergy μ (k+3) (Z t) := tsum_nonneg fun i => by positivity
    have h1 := frozenTailEnergy_physical_remainder hμ0 hμ1 (k+3) (Z t)
    rw [terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ
      ⟨ht.1,ht.2.trans_lt hS.2⟩] at h1
    exact ⟨mul_nonneg (pow_nonneg hμ0 _) h0, h1.le.trans
      (sub_le_self _ (Finset.sum_nonneg (fun _ _ => by positivity)))⟩
  have hD (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
    (hZ t ⟨ht.1,ht.2.trans_lt hS.2⟩).mono
      (fun _ hs => ⟨hs.1,hs.2.trans_lt hS.2⟩)
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht => (hD t ht).continuousWithinAt
  have hzc : ContinuousOn (fun s => Z s (k+2)) (Icc 0 S) :=
    (coord (k+2)).continuous.comp_continuousOn hc
  have hy : ContinuousOn y (Icc 0 S) := continuousOn_const.mul
    ((coord (k+3)).continuous.comp_continuousOn hc)
  let q := fun t => 2*negPart (Z t) (k+2)*(y t)^2
  let g := fun t => |Z t (k+2)| *(y t)^2
  let f := fun t => 2*(-Z t (k+2))*(y t)^2
  have hq : ContinuousOn q (Icc 0 S) := by
    have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact (continuousOn_const.mul (hm.comp_continuousOn (hzc.neg.prodMk continuousOn_const))).mul (hy.pow 2)
  have hg : ContinuousOn g (Icc 0 S) := hzc.abs.mul (hy.pow 2)
  have hf {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) :
      (∫ t in a..b, f t) = B b-B a :=
    (physical_suffix_flux_identity hμ0 hμ1 hZ ha hab (hb.trans_lt hS.2) (k+2)).symm
  let K := Icc 0 S ∩ (fun t => Z t (k+2)) ⁻¹' Ici 0
  by_cases hK : K.Nonempty
  · have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hzc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨a,ha,hmin⟩ := hcomp.exists_isLeast hK
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ a := by rw [ae_iff]; simp
    have hneg (t : ℝ) (ht : t ∈ Icc 0 a) (hne : t ≠ a) : Z t (k+2) ≤ 0 := by
      by_contra! hh
      have hka : t ∈ K := ⟨⟨ht.1,ht.2.trans ha.1.2⟩,hh.le⟩
      exact hne (ht.2.antisymm (hmin hka))
    have hpos (t : ℝ) (ht : t ∈ Icc a S) : 0 ≤ Z t (k+2) := by
      have hsub : Icc a t ⊆ Icc 0 S := Icc_subset_Icc ha.1.1 ht.2
      have hh := ahead_le hμ0 ht.1 (fun u hu => (hD u (hsub hu)).mono hsub) k
      exact neg_nonpos.mp (hh.trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.2) (Real.exp_nonneg _)))
    have hq1 : (∫ t in 0..a, q t) = ∫ t in 0..a, f t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le ha.1.1]
      exact hae.mono (fun t hne ht => by simp [q,f,negPart,max_eq_left (neg_nonneg.mpr (hneg t ⟨ht.1.le,ht.2⟩ hne))])
    have hg1 : (∫ t in 0..a, g t) = ∫ t in 0..a, (1/2 : ℝ)*f t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le ha.1.1]
      exact hae.mono (fun t hne ht => by
        dsimp [g,f]
        rw [abs_of_nonpos (hneg t ⟨ht.1.le,ht.2⟩ hne)]
        ring)
    have hq2 : (∫ t in a..S, q t) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ha.1.2] at ht
      simp [q,negPart,max_eq_right (neg_nonpos.mpr (hpos t ht))]
    have hg2 : (∫ t in a..S, g t) = ∫ t in a..S, (-1/2 : ℝ)*f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ha.1.2] at ht
      dsimp [g,f]
      rw [abs_of_nonneg (hpos t ht)]
      ring
    have hsplit {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 S)) :
        (∫ t in 0..a, f t) + (∫ t in a..S, f t) = ∫ t in 0..S, f t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hfc.mono (Icc_subset_Icc_right ha.1.2)).intervalIntegrable_of_Icc ha.1.1)
        ((hfc.mono (Icc_subset_Icc_left ha.1.1)).intervalIntegrable_of_Icc ha.1.2)
    have hqf := hsplit hq
    have hgf := hsplit hg
    rw [hq1,hq2,hf le_rfl ha.1.1 ha.1.2,add_zero] at hqf
    rw [hg1,hg2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      hf le_rfl ha.1.1 ha.1.2,hf ha.1.1 ha.1.2 le_rfl] at hgf
    exact ⟨by linarith only [hqf,(hB a ha.1).2,(hB 0 (left_mem_Icc.mpr hS.1)).1],
      by linarith only [hgf,(hB a ha.1).2,(hB 0 (left_mem_Icc.mpr hS.1)).1,
        (hB S (right_mem_Icc.mpr hS.1)).1]⟩
  · have hn (t : ℝ) (ht : t ∈ Icc 0 S) : Z t (k+2) ≤ 0 := by
      by_contra! hh
      exact hK ⟨t,ht,hh.le⟩
    have hq1 : (∫ t in 0..S, q t) = ∫ t in 0..S, f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hS.1] at ht
      simp [q,f,negPart,max_eq_left (neg_nonneg.mpr (hn t ht))]
    have hg1 : (∫ t in 0..S, g t) = ∫ t in 0..S, (1/2 : ℝ)*f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hS.1] at ht
      dsimp [g,f]
      rw [abs_of_nonpos (hn t ht)]
      ring
    rw [hq1,hg1,intervalIntegral.integral_const_mul,hf le_rfl hS.1 le_rfl]
    exact ⟨by linarith only [(hB S (right_mem_Icc.mpr hS.1)).2,(hB 0 (left_mem_Icc.mpr hS.1)).1],
      by linarith only [(hB S (right_mem_Icc.mpr hS.1)).2,(hB 0 (left_mem_Icc.mpr hS.1)).1,
        (hB S (right_mem_Icc.mpr hS.1)).1]⟩
private lemma saturation_max_le_abs (x : ℝ) : max x 0 ≤ |x| :=
  max_le (le_abs_self _) (abs_nonneg _)

private lemma saturation_deriv_max_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_right hx.le,mul_zero]
    apply (hasDerivAt_const x (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self,mul_zero]
    apply hasDerivAt_iff_tendsto.2
    simp only [sub_zero, max_self, zero_pow (by omega : (2:ℕ) ≠ 0), smul_zero, Real.norm_eq_abs]
    have hlim : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 |(0:ℝ)|) :=
        continuous_abs.continuousAt
      rwa [abs_zero] at h
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) hlim
    rw [abs_of_nonneg (sq_nonneg (max y 0))]
    by_cases hy : y = 0
    · simp [hy]
    · have hab : 0 < |y| := abs_pos.mpr hy
      have h := pow_le_pow_left₀ (le_max_right y 0) (saturation_max_le_abs y) 2
      calc
        _ ≤ |y|⁻¹ * |y|^2 := mul_le_mul_of_nonneg_left h (by positivity)
        _ = |y| := by field_simp
  · rw [max_eq_left hx.le]
    have h := (hasDerivAt_id x).pow 2
    have h' : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_left hy.le]

/-- A shell cannot remain physically saturated for more than its physical
time scale, even if signs flip at other shells. -/
theorem physical_negative_l4_occupation {μ T S : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (hS : S ∈ Ico 0 T) (k : ℕ) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    r * (∫ t in 0..S, (r^(k+3)*negPart (Z t) (k+3))^4) ≤ r^(k+3)*M^3*(5+r) := by
  intro r M
  let R := r^(k+3)
  let U := r^(k+2)
  let V := r^(k+1)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = μ := Real.sq_sqrt hμ0
  have hR : R = r*U := by dsimp [R,U]; rw [pow_succ]; ring
  have hUV : U = r*V := by dsimp [U,V]; rw [pow_succ]; ring
  have hRV : R = r^2*V := by rw [hR,hUV]; ring
  have hR0 : 0 ≤ R := pow_nonneg hr _
  have hU0 : 0 ≤ U := pow_nonneg hr _
  have hV0 : 0 ≤ V := pow_nonneg hr _
  have hM : 0 ≤ M := norm_nonneg _
  let y := fun t => -(R*Z t (k+3))
  let y' := fun t => -(R*F μ (Z t) (k+3))
  let χ := fun t => (max (y t) 0)^2
  let χ' := fun t => 2*max (y t) 0*y' t
  let v := fun t => R*(U*Z t (k+2))
  let v' := fun t => R*(U*F μ (Z t) (k+2))
  let q := fun t => 2*negPart (Z t) (k+2)*(y t)^2
  let b := fun t => r^2*M*U*|Z t (k+2)| * (y t)^2
  let f := fun t => r*(max (y t) 0)^4
  have hD (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
    (hZ t ⟨ht.1,ht.2.trans_lt hS.2⟩).mono
      (fun _ hs => ⟨hs.1,hs.2.trans_lt hS.2⟩)
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht => (hD t ht).continuousWithinAt
  have hz (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc 0 S) :=
    (coord j).continuous.comp_continuousOn hc
  have hF (j : ℕ) : ContinuousOn (fun t => F μ (Z t) (j+1)) (Icc 0 S) := by
    simp only [F_apply,prev_succ]
    exact (continuousOn_const.mul ((hz (j+2)).pow 2)).sub ((hz j).mul (hz (j+1)))
  have hy : ContinuousOn y (Icc 0 S) := (continuousOn_const.mul (hz (k+3))).neg
  have hy' : ContinuousOn y' (Icc 0 S) := (continuousOn_const.mul (hF (k+2))).neg
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hyy : ContinuousOn (fun t => max (y t) 0) (Icc 0 S) :=
    hm.comp_continuousOn (hy.prodMk continuousOn_const)
  have hv t (ht : t ∈ Icc 0 S) : HasDerivWithinAt v (v' t) (Icc 0 S) t := by
    simpa only [v,v'] using ((hasDerivWithinAt_coord (hD t ht) (k+2)).const_mul U).const_mul R
  have hχ t (ht : t ∈ Icc 0 S) : HasDerivWithinAt χ (χ' t) (Icc 0 S) t := by
    have hdy : HasDerivWithinAt y (y' t) (Icc 0 S) t := by
      simpa only [y,y'] using ((hasDerivWithinAt_coord (hD t ht) (k+3)).const_mul R).neg
    exact (saturation_deriv_max_sq (y t)).comp_hasDerivWithinAt t hdy
  have Hcoord (t : ℝ) (ht : t ∈ Icc 0 S) (j : ℕ) : |r^j*Z t j| ≤ M := by
    have h := abs_apply_le (terminalPhysicalScale μ hμ1 (Z t)) j
    rw [terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ ⟨ht.1,ht.2.trans_lt hS.2⟩] at h
    exact h
  have hvb t (ht : t ∈ Icc 0 S) : |v t| ≤ R*M := by
    change |R*(U*Z t (k+2))| ≤ R*M
    rw [abs_mul,abs_of_nonneg hR0]
    exact mul_le_mul_of_nonneg_left (Hcoord t ht (k+2)) hR0
  have hχb t (ht : t ∈ Icc 0 S) : χ t ∈ Icc 0 (M^2) := by
    refine ⟨sq_nonneg _,pow_le_pow_left₀ (le_max_right _ _) ?_ 2⟩
    exact (saturation_max_le_abs (y t)).trans (by simpa only [y,abs_neg] using Hcoord t ht (k+3))
  have hχq t (ht : t ∈ Icc 0 S) : 0 ≤ q t ∧ χ' t ≤ q t := by
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _),?_⟩
    by_cases hh : y t ≤ 0
    · simp only [χ',max_eq_right hh,mul_zero,zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _)
    · have hp := le_of_lt (lt_of_not_ge hh)
      have ha : 0 ≤ R*μ*(Z t (k+4))^2 := by positivity
      have hineq : y' t ≤ -(Z t (k+2))*y t := by
        change -(R*(μ * (Z t (k+4))^2 - Z t (k+2) * Z t (k+3))) ≤
          -(Z t (k+2)) * -(R * Z t (k+3))
        nlinarith only [ha]
      have hineq' := hineq.trans (mul_le_mul_of_nonneg_right (le_max_left _ (0 : ℝ)) hp)
      dsimp [χ',q]
      rw [max_eq_left hp]
      change y' t ≤ negPart (Z t) (k+2)*y t at hineq'
      have hh' := mul_le_mul_of_nonneg_left hineq' (show 0 ≤ 2*y t by positivity)
      nlinarith only [hh']
  have hbound t (ht : t ∈ Icc 0 S) : f t ≤ χ t*v' t+b t := by
    have hv'_eq : v' t = r*(y t)^2-r^2*(V*Z t (k+1))*(U*Z t (k+2)) := by
      change R*(U*(μ * (Z t (k+3))^2-Z t (k+1)*Z t (k+2))) =
        r*(-(R*Z t (k+3)))^2-r^2*(V*Z t (k+1))*(U*Z t (k+2))
      rw [←hr2]
      linear_combination
        (R*r*(Z t (k+3))^2)*(-hR) +
        (U*Z t (k+1)*Z t (k+2))*(-hRV)
    have hmixed : (V*Z t (k+1))*(U*Z t (k+2)) ≤ M*U*|Z t (k+2)| := by
      calc
        _ ≤ |(V*Z t (k+1))*(U*Z t (k+2))| := le_abs_self _
        _ = |V*Z t (k+1)| *(U*|Z t (k+2)|) := by rw [abs_mul,abs_mul U,abs_of_nonneg hU0]
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (Hcoord t ht (k+1)) (mul_nonneg hU0 (abs_nonneg _))
    have hxx : χ t ≤ (y t)^2 := by
      rw [← sq_abs (y t)]
      exact pow_le_pow_left₀ (le_max_right _ _) (saturation_max_le_abs _) 2
    have hb0 : 0 ≤ r^2*M*U*|Z t (k+2)| := by positivity
    have hmain : f t = r*(y t)^2*χ t := by
      by_cases hy0 : y t ≤ 0
      · simp [f,χ,max_eq_right hy0]
      · simp only [f,χ,max_eq_left (le_of_lt (lt_of_not_ge hy0))]
        ring
    have ha := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmixed (sq_nonneg r)) (sq_nonneg (max (y t) 0))
    have hb' := mul_le_mul_of_nonneg_left hxx hb0
    rw [hmain, hv'_eq]
    dsimp [b,χ] at *
    linarith only [ha,hb']
  have hflux := physical_suffix_flux_variation hμ0 hμ1 hZ hS k
  change (∫ t in 0..S, 2*negPart (Z t) (k+2)*(R*Z t (k+3))^2) ≤ M^2 ∧
      (∫ t in 0..S, |Z t (k+2)| * (R*Z t (k+3))^2) ≤ M^2 at hflux
  have hQ : (∫ t in 0..S, q t) ≤ M^2 := by simpa [q,y,neg_sq] using hflux.1
  have hB : (∫ t in 0..S, b t) ≤ r*R*M^3 := by
    have hc0 : 0 ≤ r^2*M*U := by positivity
    have hh := mul_le_mul_of_nonneg_left hflux.2 hc0
    dsimp [b,y]
    simp only [neg_sq]
    rw [show (fun t => r^2*M*U*|Z t (k+2)| * (R*Z t (k+3))^2) =
      (fun t => (r^2*M*U)*(|Z t (k+2)| * (R*Z t (k+3))^2)) by funext t; ring,
      intervalIntegral.integral_const_mul]
    exact hh.trans_eq (by rw [hR]; ring)
  have h := saturation_test_weight_bound hS.1 (mul_nonneg hR0 hM) hv hχ
    (continuousOn_const.mul (continuousOn_const.mul (hF (k+1))))
    ((continuousOn_const.mul hyy).mul hy') (continuousOn_const.mul (hyy.pow 4))
    ((continuousOn_const.mul (hm.comp_continuousOn ((hz (k+2)).neg.prodMk continuousOn_const))).mul (hy.pow 2))
    (((continuousOn_const : ContinuousOn (fun _ : ℝ => r^2*M*U) (Icc 0 S)).mul (hz (k+2)).abs).mul (hy.pow 2))
    hvb hχb hχq hQ hbound
  have hp (t : ℝ) : max (y t) 0 = R*negPart (Z t) (k+3) := by
    dsimp [y,negPart]
    by_cases hh : Z t (k+3) ≤ 0
    · rw [max_eq_left (neg_nonneg.mpr hh),max_eq_left
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hR0 hh))]
      ring
    · rw [max_eq_right (neg_nonpos.mpr (le_of_lt (lt_of_not_ge hh))),max_eq_right
          (neg_nonpos.mpr (mul_nonneg hR0 (le_of_lt (lt_of_not_ge hh))))]
      ring
  simp only [hp,intervalIntegral.integral_const_mul] at h
  change r * (∫ t in 0..S, (R*negPart (Z t) (k+3))^4) ≤ _
  calc
    _ ≤ R*M*(3*M^2+2*M^2)+∫ t in 0..S,b t := h
    _ ≤ R*M*(3*M^2+2*M^2)+r*R*M^3 := add_le_add_left hB _
    _ = _ := by ring
end Obukhov
