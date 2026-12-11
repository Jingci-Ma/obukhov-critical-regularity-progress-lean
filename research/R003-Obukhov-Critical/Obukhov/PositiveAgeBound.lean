import Obukhov.LocalizedAbsoluteFlux
import Obukhov.NormalizedTailMaxima
import Obukhov.DefectColdStep

open Set Filter MeasureTheory
open scoped Real Topology InnerProductSpace
noncomputable section
namespace Obukhov

def shellPos (z : L2) (j : ℕ) : ℝ := max (z j) 0

theorem continuousOn_shellPos {Z : ℝ → L2} {I : Set ℝ}
    (hc : ContinuousOn Z I) (j : ℕ) : ContinuousOn (fun t => shellPos (Z t) j) I := by
  unfold shellPos
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  exact hm.comp_continuousOn (((coord j).continuous.comp_continuousOn hc).prodMk continuousOn_const)

private theorem frozenTail_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (j : ℕ) (z : L2) :
    0 ≤ frozenTailEnergy μ j z := tsum_nonneg fun n => mul_nonneg (pow_nonneg hμ n) (sq_nonneg _)

private theorem frozenTail_coord_sq {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : (z j)^2 ≤ frozenTailEnergy μ j z := by
  have h := defectShell_sq_le_tail hμ.le hμ1 (fun _ => z) 0 j
  unfold defectShell defectTail at h
  rw [neg_mul,neg_sq,mul_pow,←pow_mul,Nat.mul_comm j 2,pow_mul,Real.sq_sqrt hμ.le] at h
  exact le_of_mul_le_mul_left h (pow_pos hμ _)

private theorem preterminal_cont_on {μ T a b : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ha : 0 ≤ a) (hb : b < T) :
    ContinuousOn Z (Icc a b) := fun t ht =>
  ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
    (show Icc a b ⊆ Ico 0 T from fun _ hs => ⟨ha.trans hs.1,hs.2.trans_lt hb⟩)).continuousWithinAt

/-- Positive predecessor exposure, not its pointwise peak, controls
how far a physical suffix can fall on the window. -/
theorem physical_suffix_lower_of_positive_exposure {μ T u v K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ)
    (hK : (∫ t in u..v, shellPos (Z t) k) ≤ K) :
    Real.exp (-2*K)*defectTail μ Z u (k+1) ≤ defectTail μ Z v (k+1) := by
  let E := fun t => frozenTailEnergy μ (k+1) (Z t)
  let U := clampPath huv Z
  let p := fun t => shellPos (U t) k
  let G := fun t => ∫ s in u..t, 2*p s
  let f := fun t => Real.exp (G t)*E t
  have hc := preterminal_cont_on hZ hu hv
  have hpc : Continuous p := by
    exact continuousOn_univ.mp
      (continuousOn_shellPos (Z := U) ((continuous_clampPath huv hc).continuousOn) k)
  have hp (t : ℝ) (ht : t ∈ Icc u v) : p t = shellPos (Z t) k := by
    unfold p U
    rw [clampPath_of_mem huv Z ht]
  have hG (t : ℝ) : HasDerivAt G (2*p t) t :=
    ((continuous_const.mul hpc).integral_hasStrictDerivAt u t).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  have hEc : ContinuousOn E (Icc u v) := by
    have he : E = fun t => ⟪wmul (tailWt μ (k+1)) (abs_tailWt_le hμ.le hμ1 (k+1)) (Z t),
         Z t⟫_ℝ := funext fun t => by
      exact normalizedTail_eq_inner hμ.le hμ1 (k+1) (Z t)
    rw [he]
    exact ((wmul _ _).continuous.comp_continuousOn hc).inner hc
  have hfc : ContinuousOn f (Icc u v) := (Real.continuous_exp.comp hGc).continuousOn.mul hEc
  have hD (t : ℝ) (ht : t ∈ interior (Icc u v)) :
      HasDerivAt f ((Real.exp (G t)*(2*p t))*E t +
        Real.exp (G t)*(-2*(Z t k*(Z t (k+1))^2))) t := by
    rw [interior_Icc] at ht
    exact ((hG t).exp).mul
      (frozenTailEnergy_hasDerivAt hμ.le hμ1 hZ ⟨hu.trans_lt ht.1,ht.2.trans hv⟩ k)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc u v) hfc
    (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [(hD t ht).deriv]
      rw [interior_Icc] at ht
      have hc := frozenTail_coord_sq hμ hμ1 (k+1) (Z t)
      have hp0 : 0 ≤ p t := le_max_right _ _
      have hsite : Z t k ≤ p t := by rw [hp t ⟨ht.1.le,ht.2.le⟩]; exact le_max_left _ _
      have hh := mul_le_mul hsite hc (sq_nonneg _) hp0
      change Z t k*(Z t (k+1))^2 ≤ p t*E t at hh
      have he := mul_nonneg (Real.exp_pos (G t)).le (sub_nonneg.mpr hh)
      nlinarith only [he])
  have h := hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  have hGu : G u = 0 := intervalIntegral.integral_same
  have hGv : G v ≤ 2*K := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (intervalIntegral.integral_congr ?_).le.trans hK
    intro t ht
    rw [uIcc_of_le huv] at ht
    exact hp t ht
  change Real.exp (G u)*E u ≤ Real.exp (G v)*E v at h
  rw [hGu,Real.exp_zero,one_mul] at h
  have hE0 : 0 ≤ E u := frozenTail_nonneg hμ.le _ _
  have hEh : Real.exp (-G v)*E u ≤ E v := by
    have hb := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-G v))
    have he : Real.exp (-G v)*(Real.exp (G v)*E v) = E v := by
      rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    exact hb.trans_eq he
  have hEf := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hGv)) hE0).trans hEh
  unfold defectTail
  rw [show (-2:ℝ)*K = -(2*K) by ring]
  change Real.exp (-(2*K))*(μ^(k+1)*E u) ≤ μ^(k+1)*E v
  calc
    _ = μ^(k+1)*(Real.exp (-(2*K))*E u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hEf (pow_nonneg hμ.le (k+1))


/-- Select a controlled endpoint in a time interval from its integral. -/
private theorem exists_le_average {a b K : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hK : (∫ t in a..b, f t) ≤ K) :
    ∃ t ∈ Icc a b, f t ≤ K/(b-a) := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a b).Nonempty from ⟨a,left_mem_Icc.mpr hab.le⟩) hc
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ => f t) volume a b)
    (hc.intervalIntegrable_of_Icc hab.le) (fun u hu => hm hu)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
  exact ⟨t,ht,(le_div_iff₀ (sub_pos.mpr hab)).2 (hh.trans hK)⟩

set_option maxHeartbeats 2800000 in
/-- Under a positive-exposure cap on a proper age window, the normalized
pointwise tail feedback has the same sublinear exponent as the negative
cold-cone argument. The integration endpoint is chosen separately for
each shell so the positive signed endpoint cannot overwhelm the estimate. -/
theorem positive_age_midpoint_improves {μ T S u C K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huS : u < S) (hST : S < T) (hC : 1 ≤ C) (hK : 0 ≤ K)
    (hB : ∀ t ∈ Ico u S, ∀ j : ℕ,
      defectTail μ Z t j ≤ C*((Real.sqrt μ)^j/(S-t))^2)
    (hAge : ∀ j : ℕ, (∫ t in u..u+3*(S-u)/4, shellPos (Z t) j) ≤ K)
    (j : ℕ) (hj : 4 ≤ j) :
    defectTail μ Z u j ≤
      (2*(9+4*K)*Real.exp (2*K)/(μ*(1-μ)))*
        (Real.sqrt C*Real.sqrt (Real.sqrt C))*((Real.sqrt μ)^j/(S-u))^2 := by
  let r := Real.sqrt μ
  let A := S-u
  let m := u+A/2
  let b := u+3*A/4
  let H := Real.sqrt C
  let R := Real.sqrt H
  let Q := ((9+4*K)*(H*R))/(r^2*A)
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr2 : r^2 = μ := Real.sq_sqrt hμ.le
  have hA : 0 < A := sub_pos.mpr huS
  have hL : 0 < A/2 := by positivity
  have hA4 : 0 < A/4 := by positivity
  have hum : u ≤ m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m,b]; linarith
  have hbS : b < S := by dsimp [b,A]; linarith
  have hbT : b < T := hbS.trans hST
  have hAm : m-u = A/2 := by dsimp [m]; ring
  have hAb : b-m = A/4 := by dsimp [m,b]; ring
  have hZc := preterminal_cont_on hZ hu hbT
  have hpc (l : ℕ) := continuousOn_shellPos hZc l
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hH1 : 1 ≤ H := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hC
  have hR1 : 1 ≤ R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH1
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hHR : 1 ≤ H*R := by nlinarith only [hH1, hR1, mul_nonneg (sub_nonneg.mpr hH1) (sub_nonneg.mpr hR1)]
  have hHle : H ≤ H*R := by nlinarith only [mul_nonneg hH0 (sub_nonneg.mpr hR1)]
  have hH2 : H^2 = C := Real.sq_sqrt hC0
  have hR2 : R^2 = H := Real.sq_sqrt hH0
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hcapSub (a z : ℝ) (ha : u ≤ a) (haz : a ≤ z) (hzb : z ≤ b) (l : ℕ) :
      (∫ t in a..z, shellPos (Z t) l) ≤ K :=
    (intervalIntegral.integral_mono_interval ha haz hzb
      (Eventually.of_forall (fun _ => le_max_right _ _))
      ((hpc l).intervalIntegrable_of_Icc (hum.trans hmb.le))).trans (hAge l)
  have hshell (t : ℝ) (ht : t ∈ Ico u S) (k : ℕ) :
      |defectShell μ Z t k| ≤ H*(r^k/(S-t)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
      (show 0 ≤ H*(r^k/(S-t)) from mul_nonneg hH0
        (div_nonneg (pow_nonneg hr.le _) (sub_nonneg.mpr ht.2.le)))
    rw [sq_abs,mul_pow,hH2]
    exact (defectShell_sq_le_tail hμ.le hμ1.le Z t k).trans (hB t ht k)
  have hI (l : ℕ) (hl : j ≤ l) : (∫ t in u..m, (defectShell μ Z t l)^2) ≤ Q*μ^l := by
    let k := l-4
    have hk : k+4 = l := by dsimp [k]; omega
    let p := r^(k+2)
    have hp : 0 < p := pow_pos hr _
    let U := 4*H*p/A
    let D := C*(4*r*p/A)^2
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    obtain ⟨v,hv,hend⟩ := exists_le_average hmb
      ((hpc (k+3)).mono (Icc_subset_Icc_left hum))
      (hcapSub m b hum hmb.le le_rfl (k+3))
    have huv := hum.trans hv.1
    have hvS := hv.2.trans_lt hbS
    have hvT := hvS.trans hST
    have hr3 : r^(k+3) = r*p := by dsimp [p]; rw [pow_succ]; ring
    have hr4 : r^(k+4) = r^2*p := by rw [show k+4=(k+3)+1 by omega,pow_succ,hr3]; ring
    have hage (t : ℝ) (ht : t ∈ Icc u v) : A/4 ≤ S-t := by
      have := ht.2.trans hv.2
      dsimp [A,b] at *
      linarith
    have hUcap (t : ℝ) (ht : t ∈ Icc u v) :
        |defectShell μ Z t (k+2)| ≤ U := by
      have hb := hshell t ⟨ht.1,ht.2.trans_lt hvS⟩ (k+2)
      have he : p/(S-t) ≤ p/(A/4) := div_le_div_of_nonneg_left hp.le hA4 (hage t ht)
      exact hb.trans ((mul_le_mul_of_nonneg_left he hH0).trans_eq (by dsimp [U]; field_simp [hA.ne']))
    have hDcap (t : ℝ) (ht : t ∈ Icc u v) : defectTail μ Z t (k+3) ≤ D := by
      have hb := hB t ⟨ht.1,ht.2.trans_lt hvS⟩ (k+3)
      rw [hr3] at hb
      have he : (r*p)/(S-t) ≤ (r*p)/(A/4) :=
        div_le_div_of_nonneg_left (mul_nonneg hr.le hp.le) hA4 (hage t ht)
      exact hb.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (mul_nonneg hr.le hp.le) (by linarith [hage t ht])) he 2)
        hC0).trans_eq (by dsimp [D]; field_simp [hA.ne']))
    have hrec := physical_l2_recurrence_all_signs hμ.le hμ1.le hZ hu huv hvT k hU hUcap hDcap
    change (∫ t in u..v, (defectShell μ Z t (k+4))^2) ≤
        r^(k+3)*(defectShell μ Z u (k+3)-defectShell μ Z v (k+3)) +
        r*Real.sqrt (((v-u)*U)*(p*(D-(defectTail μ Z u (k+3)+defectTail μ Z v (k+3))/2))) at hrec
    rw [hr3] at hrec
    have hPos : shellPos (Z v) (k+3) ≤ 4*K/A := by
      rw [hAb] at hend
      exact hend.trans_eq (by field_simp [hA.ne'])
    have hP1 : defectShell μ Z u (k+3) ≤ H*(r*p/A) := by
      have hh := hshell u ⟨le_rfl,huS⟩ (k+3)
      rw [hr3] at hh
      exact (le_abs_self _).trans hh
    have hP2 : -defectShell μ Z v (k+3) ≤ (r*p)*(4*K/A) := by
      have hh := (le_max_left (Z v (k+3)) 0).trans hPos
      unfold defectShell
      rw [hr3,neg_mul,neg_neg]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have hsource : (r*p)*(defectShell μ Z u (k+3)-defectShell μ Z v (k+3)) ≤
        (H+4*K)*(r*p)^2/A := by
      have hh := mul_le_mul_of_nonneg_left (add_le_add hP1 hP2) (mul_nonneg hr.le hp.le)
      exact hh.trans_eq (by ring)
    have hBnon (t : ℝ) : 0 ≤ defectTail μ Z t (k+3) :=
      mul_nonneg (pow_nonneg hμ.le _) (frozenTail_nonneg hμ.le _ _)
    have hfirst : (v-u)*U ≤ 4*H*p := by
      have hlen : v-u ≤ A := sub_le_sub_right hvS.le _
      exact (mul_le_mul_of_nonneg_right hlen hU).trans_eq (by dsimp [U]; field_simp [hA.ne'])
    have hsecond : p*(D-(defectTail μ Z u (k+3)+defectTail μ Z v (k+3))/2) ≤ p*D := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (add_nonneg (hBnon u) (hBnon v)) (by norm_num))) hp.le
    have hrhs : (4*H*p)*(p*D) = (8*H*R*r*p^2/A)^2 := by
      dsimp only [D]
      simp only [div_pow,mul_pow,hR2,hH2]
      ring
    have hsecond0 : 0 ≤ p*(D-(defectTail μ Z u (k+3)+defectTail μ Z v (k+3))/2) := by
      apply mul_nonneg hp.le
      linarith only [hDcap u ⟨le_rfl,huv⟩, hDcap v ⟨huv,le_rfl⟩]
    have hprod := mul_le_mul hfirst hsecond hsecond0 (show 0 ≤ 4*H*p by positivity)
    have hsqrt := Real.sqrt_le_sqrt (hprod.trans_eq hrhs)
    rw [Real.sqrt_sq (by positivity : 0 ≤ 8*H*R*r*p^2/A)] at hsqrt
    have hsqrt' := mul_le_mul_of_nonneg_left hsqrt hr.le
    have he := hrec.trans (add_le_add hsource hsqrt')
    have hbnd : (H+4*K)*(r*p)^2/A+r*(8*H*R*r*p^2/A) ≤ Q*(r^(k+4))^2 := by
      have hsum : H+4*K ≤ (1+4*K)*(H*R) := by
        nlinarith only [hHle,mul_nonneg hK (sub_nonneg.mpr hHR)]
      have hh := mul_le_mul_of_nonneg_right hsum (show 0 ≤ (r*p)^2/A by positivity)
      rw [hr4]
      dsimp [Q]
      have heq : (9+4*K)*(H*R)/(r^2*A)*(r^2*p)^2 =
          (1+4*K)*(H*R)*(r*p)^2/A + r*(8*H*R*r*p^2/A) := by
        field_simp [hr.ne',hA.ne']
        ring
      rw [heq]
      have hf := add_le_add_right hh (r*(8*H*R*r*p^2/A))
      convert hf using 1 <;> ring
    have hsum := he.trans hbnd
    rw [←pow_mul,Nat.mul_comm (k+4) 2,pow_mul,hr2,hk] at hsum
    have hIc : ContinuousOn (fun t => (defectShell μ Z t l)^2) (Icc u b) :=
      (continuousOn_const.mul ((coord l).continuous.comp_continuousOn hZc)).pow 2
    have hIm := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hum hv.1
      (Eventually.of_forall (fun t => sq_nonneg (defectShell μ Z t l)))
      ((hIc.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc huv)
    exact hIm.trans hsum
  have hlow (t : ℝ) (ht : t ∈ Icc u m) :
      Real.exp (-2*K)*defectTail μ Z u j ≤ defectTail μ Z t j := by
    let k := j-1
    have hk : k+1 = j := by dsimp [k]; omega
    have hh := physical_suffix_lower_of_positive_exposure hμ hμ1.le hZ hu ht.1
      (ht.2.trans_lt (hmb.trans hbT)) k
      (hcapSub u t le_rfl ht.1 (ht.2.trans hmb.le) k)
    rwa [hk] at hh
  have hsum := scalar_bound_of_integrated_shells hμ.le hμ1 hZ hu hum
    (hmb.trans hbT) j hlow hQ hI
  rw [hAm] at hsum
  have hden : 0 < (A/2)*Real.exp (-2*K) := mul_pos hL (Real.exp_pos _)
  have hh : defectTail μ Z u j ≤ ((1-μ)⁻¹*(Q*μ^j))/((A/2)*Real.exp (-2*K)) := by
    apply (le_div_iff₀ hden).2
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hsum
  convert hh using 1
  have he : μ^j = (r^j)^2 := by rw [←pow_mul,Nat.mul_comm j 2,pow_mul,hr2]
  rw [he]
  dsimp only [Q,H,R]
  rw [hr2, show (-2:ℝ)*K = -(2*K) by ring, Real.exp_neg]
  change (2*(9+4*K)*Real.exp (2*K)/(μ*(1-μ)))*
    (Real.sqrt C*Real.sqrt (Real.sqrt C))*(r^j/A)^2 = _
  field_simp [hA.ne',hμ.ne',ne_of_gt (sub_pos.mpr hμ1), (Real.exp_pos (2*K)).ne']

end Obukhov
