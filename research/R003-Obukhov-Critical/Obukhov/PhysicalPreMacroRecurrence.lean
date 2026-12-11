import Obukhov.PhysicalSaturation

/-! The exact local square-occupation recurrence in a cold physical suffix. -/
open Set MeasureTheory
noncomputable section
namespace Obukhov

theorem weighted_integral_mul_le_sqrt {u v : ℝ} (huv : u ≤ v) {p f : ℝ → ℝ}
    (hp : ContinuousOn p (Icc u v)) (hf : ContinuousOn f (Icc u v))
    (h0 : ∀ t ∈ Icc u v, 0 ≤ p t) :
    (∫ t in u..v, p t*f t) ≤ Real.sqrt ((∫ t in u..v, p t)*(∫ t in u..v, p t*(f t)^2)) := by
  let A := ∫ t in u..v, p t
  let B := ∫ t in u..v, p t*f t
  let D := ∫ t in u..v, p t*(f t)^2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg huv h0
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg huv
    (fun t ht => mul_nonneg (h0 t ht) (sq_nonneg _))
  have hi (b : ℝ) : 0 ≤ D - 2*b*B+b^2*A := by
    have hh : 0 ≤ ∫ t in u..v, p t*(f t-b)^2 :=
      intervalIntegral.integral_nonneg huv (fun t ht => mul_nonneg (h0 t ht) (sq_nonneg _))
    have he : (fun t => p t*(f t-b)^2) =
       fun t => (p t*(f t)^2-(2*b)*(p t*f t))+(b^2)*p t := by
      funext t
      ring
    rw [he] at hh
    have h1 : IntervalIntegrable (fun t => p t*(f t)^2) volume u v :=
      (hp.mul (hf.pow 2)).intervalIntegrable_of_Icc huv
    have h2 : IntervalIntegrable (fun t => (2*b)*(p t*f t)) volume u v :=
      (continuousOn_const.mul (hp.mul hf)).intervalIntegrable_of_Icc huv
    have h3 : IntervalIntegrable (fun t => (b^2)*p t) volume u v :=
      (continuousOn_const.mul hp).intervalIntegrable_of_Icc huv
    rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
    exact hh
  change B ≤ Real.sqrt (A*D)
  by_cases hB : B ≤ 0
  · exact hB.trans (Real.sqrt_nonneg _)
  have hBp := lt_of_not_ge hB
  rcases hA.eq_or_lt with hA0 | hAp
  · have hh := hi ((D+1)/(2*B))
    have hmul : 2*((D+1)/(2*B))*B = D+1 := by field_simp
    rw [← hA0,mul_zero,hmul] at hh
    linarith
  · have hh := mul_nonneg (hi (B/A)) hA
    have he : (D-2*(B/A)*B+(B/A)^2*A)*A = A*D-B^2 := by
      field_simp
      ring
    rw [he] at hh
    exact (Real.le_sqrt hBp.le (mul_nonneg hA hD)).2 (by linarith)

/-- Physical square occupation of the next shell is bounded by the previous
initial amplitude and the actual incoming flux. The weighted Cauchy step
uses only nonnegativity of the older mode. -/
theorem physical_preMacro_l2_recurrence {μ T u v U : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (n : ℕ)
    (hU : 0 ≤ U)
    (hold : ∀ t ∈ Icc u v, 0 ≤ -(Real.sqrt μ)^(n+1)*Z t (n+1))
    (hmid : 0 ≤ -(Real.sqrt μ)^(n+2)*Z v (n+2))
    (hcold : ∀ t ∈ Icc u v, -(Real.sqrt μ)^(n+1)*Z t (n+1) ≤ U) :
    let r := Real.sqrt μ
    let P := fun (t : ℝ) (j : ℕ) => -(r^j)*Z t j
    let B := fun (t : ℝ) (j : ℕ) => μ^j*frozenTailEnergy μ j (Z t)
    (∫ t in u..v, (P t (n+3))^2) ≤ r^(n+2)*P u (n+2) +
      r * Real.sqrt (((v-u)*U)*(r^(n+1)*B v (n+2)/2)) := by
  intro r P B
  let R := r^(n+2)
  let V := r^(n+1)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = μ := Real.sq_sqrt hμ0
  have hR : R = r*V := by dsimp [R,V]; rw [pow_succ]; ring
  have hR0 : 0 ≤ R := pow_nonneg hr _
  have hV0 : 0 ≤ V := pow_nonneg hr _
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
  have hcs := weighted_integral_mul_le_sqrt huv (hPc (n+1)) (hPc (n+2)) hold
  have holdI : (∫ t in u..v, P t (n+1)) ≤ (v-u)*U := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) huv
      ((hPc _).intervalIntegrable_of_Icc huv) intervalIntegrable_const hcold
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  have hflux := physical_suffix_flux_identity hμ0 hμ1 hZ hu huv hv (n+1)
  change B v (n+2)-B u (n+2) =
    (∫ t in u..v, 2*(-Z t (n+1))*(R*Z t (n+2))^2) at hflux
  have hB0 : 0 ≤ B u (n+2) := mul_nonneg (pow_nonneg hμ0 _)
    (tsum_nonneg (fun i => by positivity))
  have hfluxEq : (∫ t in u..v, P t (n+1)*(P t (n+2))^2) =
      (V/2)*(B v (n+2)-B u (n+2)) := by
    rw [hflux, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change (-V*Z t (n+1))*(-R*Z t (n+2))^2 =
      V/2*(2*(-Z t (n+1))*(R*Z t (n+2))^2)
    ring
  have hflux_le : (∫ t in u..v, P t (n+1)*(P t (n+2))^2) ≤ V*B v (n+2)/2 := by
    rw [hfluxEq]
    have hh := mul_le_mul_of_nonneg_left (sub_le_self (B v (n+2)) hB0)
      (div_nonneg hV0 (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [hh]
  have hzn : 0 ≤ (∫ t in u..v, P t (n+1)*(P t (n+2))^2) :=
    intervalIntegral.integral_nonneg huv (fun t ht => mul_nonneg (hold t ht) (sq_nonneg _))
  have hcs' := hcs.trans (Real.sqrt_le_sqrt
    (mul_le_mul holdI hflux_le hzn (mul_nonneg (sub_nonneg.mpr huv) hU)))
  have hbound := mul_le_mul_of_nonneg_left hcs' hr
  have hterm : 0 ≤ R*P v (n+2) := mul_nonneg hR0 hmid
  linarith only [hftc,hbound,hterm]
end Obukhov
