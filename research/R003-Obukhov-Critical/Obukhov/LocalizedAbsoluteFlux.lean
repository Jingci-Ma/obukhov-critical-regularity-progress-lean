import Obukhov.PhysicalPreMacroRecurrence
import Obukhov.DefectTailBounds

/-! Local physical flux variation with signed endpoint accounting, not a
bound over the entire lifespan. -/
open Set MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

/-- A one-switch estimate with the actual maximum local suffix as a cap.
The positive and total-variation budgets retain both endpoints. -/
theorem local_physical_suffix_flux_variation {μ T u v C : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ)
    (hcap : ∀ t ∈ Icc u v, defectTail μ Z t (k+3) ≤ C) :
    let B := fun t => defectTail μ Z t (k+3)
    let y := fun t => (Real.sqrt μ)^(k+3)*Z t (k+3)
    (∫ t in u..v, 2*negPart (Z t) (k+2)*(y t)^2) ≤ C-B u ∧
    (∫ t in u..v, |Z t (k+2)| *(y t)^2) ≤ C-(B u+B v)/2 := by
  intro B y
  have hB (t : ℝ) (ht : t ∈ Icc u v) : B t ≤ C := hcap t ht
  have hD (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc u v) t :=
    (hZ t ⟨hu.trans ht.1,ht.2.trans_lt hv⟩).mono
      (fun _ hs => ⟨hu.trans hs.1,hs.2.trans_lt hv⟩)
  have hc : ContinuousOn Z (Icc u v) := fun t ht => (hD t ht).continuousWithinAt
  have hzc : ContinuousOn (fun s => Z s (k+2)) (Icc u v) :=
    (coord (k+2)).continuous.comp_continuousOn hc
  have hy : ContinuousOn y (Icc u v) := continuousOn_const.mul
    ((coord (k+3)).continuous.comp_continuousOn hc)
  let q := fun t => 2*negPart (Z t) (k+2)*(y t)^2
  let g := fun t => |Z t (k+2)| *(y t)^2
  let f := fun t => 2*(-Z t (k+2))*(y t)^2
  have hq : ContinuousOn q (Icc u v) := by
    have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact (continuousOn_const.mul (hm.comp_continuousOn (hzc.neg.prodMk continuousOn_const))).mul (hy.pow 2)
  have hg : ContinuousOn g (Icc u v) := hzc.abs.mul (hy.pow 2)
  have hf {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ v) :
      (∫ t in a..b, f t) = B b-B a :=
    (physical_suffix_flux_identity hμ0 hμ1 hZ ha hab (hb.trans_lt hv) (k+2)).symm
  let K := Icc u v ∩ (fun t => Z t (k+2)) ⁻¹' Ici 0
  by_cases hK : K.Nonempty
  · have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hzc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨a,ha,hmin⟩ := hcomp.exists_isLeast hK
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ a := by rw [ae_iff]; simp
    have hneg (t : ℝ) (ht : t ∈ Icc u a) (hne : t ≠ a) : Z t (k+2) ≤ 0 := by
      by_contra! hh
      have hka : t ∈ K := ⟨⟨ht.1,ht.2.trans ha.1.2⟩,hh.le⟩
      exact hne (ht.2.antisymm (hmin hka))
    have hpos (t : ℝ) (ht : t ∈ Icc a v) : 0 ≤ Z t (k+2) := by
      have hsub : Icc a t ⊆ Icc u v := Icc_subset_Icc ha.1.1 ht.2
      have hh := ahead_le hμ0 ht.1 (fun u hu => (hD u (hsub hu)).mono hsub) k
      exact neg_nonpos.mp (hh.trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.2) (Real.exp_nonneg _)))
    have hq1 : (∫ t in u..a, q t) = ∫ t in u..a, f t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le ha.1.1]
      exact hae.mono (fun t hne ht => by simp [q,f,negPart,max_eq_left (neg_nonneg.mpr (hneg t ⟨ht.1.le,ht.2⟩ hne))])
    have hg1 : (∫ t in u..a, g t) = ∫ t in u..a, (1/2 : ℝ)*f t := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le ha.1.1]
      exact hae.mono (fun t hne ht => by
        dsimp [g,f]
        rw [abs_of_nonpos (hneg t ⟨ht.1.le,ht.2⟩ hne)]
        ring)
    have hq2 : (∫ t in a..v, q t) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ha.1.2] at ht
      simp [q,negPart,max_eq_right (neg_nonpos.mpr (hpos t ht))]
    have hg2 : (∫ t in a..v, g t) = ∫ t in a..v, (-1/2 : ℝ)*f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ha.1.2] at ht
      dsimp [g,f]
      rw [abs_of_nonneg (hpos t ht)]
      ring
    have hsplit {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc u v)) :
        (∫ t in u..a, f t) + (∫ t in a..v, f t) = ∫ t in u..v, f t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hfc.mono (Icc_subset_Icc_right ha.1.2)).intervalIntegrable_of_Icc ha.1.1)
        ((hfc.mono (Icc_subset_Icc_left ha.1.1)).intervalIntegrable_of_Icc ha.1.2)
    have hqf := hsplit hq
    have hgf := hsplit hg
    rw [hq1,hq2,hf hu ha.1.1 ha.1.2,add_zero] at hqf
    rw [hg1,hg2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      hf hu ha.1.1 ha.1.2,hf (hu.trans ha.1.1) ha.1.2 le_rfl] at hgf
    exact ⟨by linarith only [hqf,hB a ha.1],
      by linarith only [hgf,hB a ha.1]⟩
  · have hn (t : ℝ) (ht : t ∈ Icc u v) : Z t (k+2) ≤ 0 := by
      by_contra! hh
      exact hK ⟨t,ht,hh.le⟩
    have hq1 : (∫ t in u..v, q t) = ∫ t in u..v, f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      simp [q,f,negPart,max_eq_left (neg_nonneg.mpr (hn t ht))]
    have hg1 : (∫ t in u..v, g t) = ∫ t in u..v, (1/2 : ℝ)*f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      dsimp [g,f]
      rw [abs_of_nonpos (hn t ht)]
      ring
    rw [hq1,hg1,intervalIntegral.integral_const_mul,hf hu huv le_rfl]
    exact ⟨by linarith only [hB v (right_mem_Icc.mpr huv)],
      by linarith only [hB v (right_mem_Icc.mpr huv)]⟩

/-- An all-sign square-occupation recurrence. It preserves the signed
endpoint change of the middle shell and charges only local absolute
physical flux, with both suffix endpoint values subtracted. -/
theorem physical_l2_recurrence_all_signs {μ T u v U C : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ)
    (hU : 0 ≤ U)
    (hold : ∀ t ∈ Icc u v, |defectShell μ Z t (k+2)| ≤ U)
    (hcap : ∀ t ∈ Icc u v, defectTail μ Z t (k+3) ≤ C) :
    let r := Real.sqrt μ
    let P := defectShell μ Z
    let B := defectTail μ Z
    (∫ t in u..v, (P t (k+4))^2) ≤ r^(k+3)*(P u (k+3)-P v (k+3)) +
      r * Real.sqrt (((v-u)*U)*(r^(k+2)*(C-(B u (k+3)+B v (k+3))/2))) := by
  intro r P B
  let n := k+1
  let R := r^(n+2)
  let V := r^(n+1)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = μ := Real.sq_sqrt hμ0
  have hR : R = r*V := by dsimp [R,V]; rw [pow_succ]; ring
  have hD (t : ℝ) (ht : t ∈ Icc u v) : HasDerivWithinAt Z (F μ (Z t)) (Icc u v) t :=
    (hZ t ⟨hu.trans ht.1,ht.2.trans_lt hv⟩).mono (fun _ hs => ⟨hu.trans hs.1,hs.2.trans_lt hv⟩)
  have hc : ContinuousOn Z (Icc u v) := fun t ht => (hD t ht).continuousWithinAt
  have hzc (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc u v) :=
    (coord j).continuous.comp_continuousOn hc
  have hPc (j : ℕ) : ContinuousOn (fun t => P t j) (Icc u v) :=
    continuousOn_const.mul (hzc j)
  let f := fun t => R*P t (n+2)
  let f' := fun t => r*(P t (n+1)*P t (n+2))-(P t (n+3))^2
  have hdf (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt f (f' t) t := by
    have hz := (hasDerivWithinAt_coord (hD t (Ioo_subset_Icc_self ht)) (n+2)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hz' := (hz.const_mul (-R)).const_mul R
    convert hz' using 1
    change r*((-V*Z t (n+1))*(-R*Z t (n+2)))-(-(r^(n+3))*Z t (n+3))^2 =
      R*(-R*(μ*(Z t (n+3))^2-Z t (n+1)*Z t (n+2)))
    have hP3 : r^(n+3) = r*R := by dsimp [R]; rw [pow_succ]; ring
    rw [hP3, ← hr2,hR]
    ring
  have hiA : IntervalIntegrable (fun t => P t (n+1)*P t (n+2)) volume u v :=
    ((hPc _).mul (hPc _)).intervalIntegrable_of_Icc huv
  have hiB : IntervalIntegrable (fun t => (P t (n+3))^2) volume u v :=
    ((hPc _).pow 2).intervalIntegrable_of_Icc huv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (continuousOn_const.mul (hPc (n+2))) hdf
    ((hiA.const_mul r).sub hiB)
  change (∫ t in u..v, r*(P t (n+1)*P t (n+2))-(P t (n+3))^2) =
    R*P v (n+2)-R*P u (n+2) at hftc
  rw [intervalIntegral.integral_sub (hiA.const_mul r) hiB,intervalIntegral.integral_const_mul] at hftc
  let A := fun t => |P t (n+1)|
  have hAc : ContinuousOn A (Icc u v) := (hPc (n+1)).abs
  have hcs := weighted_integral_mul_le_sqrt huv hAc ((hPc (n+2)).abs)
    (fun t _ => abs_nonneg (P t (n+1)))
  change (∫ t in u..v, |P t (n+1)| *|P t (n+2)|) ≤
    Real.sqrt ((∫ t in u..v, A t)*(∫ t in u..v, A t*(|P t (n+2)|)^2)) at hcs
  simp only [sq_abs] at hcs
  have hcross : (∫ t in u..v, P t (n+1)*P t (n+2)) ≤
      ∫ t in u..v, |P t (n+1)| *|P t (n+2)| := by
    apply intervalIntegral.integral_mono_on (μ := volume) huv hiA
      ((hAc.mul (hPc (n+2)).abs).intervalIntegrable_of_Icc huv)
    intro t _
    rw [← abs_mul]
    exact le_abs_self _
  have holdI : (∫ t in u..v, A t) ≤ (v-u)*U := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) huv
      (hAc.intervalIntegrable_of_Icc huv) intervalIntegrable_const hold
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  have hflux := (local_physical_suffix_flux_variation hμ0 hμ1 hZ hu huv hv k hcap).2
  have hfluxEq : (∫ t in u..v, A t*(P t (n+2))^2) =
      V*(∫ t in u..v, |Z t (k+2)| *((Real.sqrt μ)^(k+3)*Z t (k+3))^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change |-V*Z t (k+2)| *(-R*Z t (k+3))^2 =
      V*(|Z t (k+2)| *(R*Z t (k+3))^2)
    rw [abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hr _)]
    ring
  have hflux_le : (∫ t in u..v, A t*(P t (n+2))^2) ≤
      V*(C-(B u (n+2)+B v (n+2))/2) := by
    rw [hfluxEq]
    exact mul_le_mul_of_nonneg_left hflux (pow_nonneg hr _)
  have hzn : 0 ≤ (∫ t in u..v, A t*(P t (n+2))^2) :=
    intervalIntegral.integral_nonneg huv (fun t _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hcs' := hcross.trans (hcs.trans (Real.sqrt_le_sqrt
    (mul_le_mul holdI hflux_le hzn (mul_nonneg (sub_nonneg.mpr huv) hU))))
  have hbound := mul_le_mul_of_nonneg_left hcs' hr
  change (∫ t in u..v, (P t (n+3))^2) ≤ R*(P u (n+2)-P v (n+2)) +
    r*Real.sqrt (((v-u)*U)*(V*(C-(B u (n+2)+B v (n+2))/2)))
  linarith only [hftc,hbound]

end Obukhov
