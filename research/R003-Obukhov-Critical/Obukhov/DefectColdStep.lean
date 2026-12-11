import Obukhov.DefectTailBounds
import Obukhov.PhysicalPreMacroRecurrence

open Set MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

/-- Arithmetic for the flux/Cauchy estimate at the midpoint of a proper
horizon. Supplying the recurrence avoids any n-dependent constants. -/
theorem defect_cold_midpoint_shell_arithmetic {r p A C I P B : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hA : 0 < A) (hC : 1 ≤ C)
    (hP : P ≤ Real.sqrt C*(r*p/A))
    (hB : B ≤ C*(r*p/(A/2))^2)
    (hrec : I ≤ (r*p)*P +
      r*Real.sqrt (((A/2)*(Real.sqrt C*(p/(A/2))))*(p*B/2))) :
    I ≤ (3*(Real.sqrt C*Real.sqrt (Real.sqrt C))/(r^2*A))*(r^2*p)^2 := by
  let H := Real.sqrt C
  let R := Real.sqrt H
  have hH : 1 ≤ H := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt hC)
  have hR : 1 ≤ R := by
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt hH)
  have hH2 : H^2 = C := Real.sq_sqrt (zero_le_one.trans hC)
  have hR2 : R^2 = H := Real.sq_sqrt (zero_le_one.trans hH)
  have hA2 : 0 < A/2 := by positivity
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hU0 : 0 ≤ (A/2)*(H*(p/(A/2))) := by positivity
  change P ≤ H*(r*p/A) at hP
  change I ≤ (r*p)*P + r*Real.sqrt (((A/2)*(H*(p/(A/2))))*(p*B/2)) at hrec
  have hF : ((A/2)*(H*(p/(A/2))))*(p*B/2) ≤ (H*R*r*p^2/(A/2))^2 := by
    have he : (A/2)*(H*(p/(A/2))) = H*p := by field_simp [hA.ne']
    rw [he]
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hp.le)
        (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ H*p by positivity)
    refine hmul.trans ?_
    have hnon : 0 ≤ C*H*r^2*p^4/(A/2)^2 := by positivity
    have heq : H*p*(p*(C*(r*p/(A/2))^2)/2) = (C*H*r^2*p^4/(A/2)^2)/2 := by ring
    have hrhs : (H*R*r*p^2/(A/2))^2 = C*H*r^2*p^4/(A/2)^2 := by
      simp only [div_pow,mul_pow,hR2,hH2]
      ring
    rw [heq,hrhs]
    linarith only [hnon]
  have hs := Real.sqrt_le_sqrt hF
  rw [Real.sqrt_sq (by positivity : 0 ≤ H*R*r*p^2/(A/2))] at hs
  have htop := hrec.trans (add_le_add (mul_le_mul_of_nonneg_left hP (mul_nonneg hr.le hp.le))
    (mul_le_mul_of_nonneg_left hs hr.le))
  have hHle : H ≤ H*R := by nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hR)]
  have ha : (r*p)*(H*(r*p/A)) ≤ (r*p)*(H*R*(r*p/A)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHle (by positivity)) (by positivity)
  refine htop.trans ((add_le_add_right ha _).trans_eq ?_)
  dsimp [H,R]
  field_simp [hr.ne',hA.ne']
  ring


set_option maxHeartbeats 1600000 in
/-- A quadratic normalized tail envelope on a proper horizon improves
its amplitude by a three-quarter power on a negative cold window. -/
theorem defect_cold_midpoint_improves {μ T S u C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huS : u < S) (hST : S < T) (hC : 1 ≤ C)
    (hB : ∀ t ∈ Ico 0 S, ∀ j : ℕ,
      defectTail μ Z t j ≤ C*((Real.sqrt μ)^j/(S-t))^2)
    (j : ℕ) (hj : 3 ≤ j)
    (hSign : ∀ l ≥ j-2, ∀ t ∈ Icc u ((u+S)/2), Z t l ≤ 0) :
    defectTail μ Z u j ≤
      (6/ (μ*(1-μ)))*(Real.sqrt C*Real.sqrt (Real.sqrt C))*((Real.sqrt μ)^j/(S-u))^2 := by
  let r := Real.sqrt μ
  let A := S-u
  let v := (u+S)/2
  let H := Real.sqrt C
  let R := Real.sqrt H
  let Q := 3*(H*R)/(r^2*A)
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr2 : r^2 = μ := Real.sq_sqrt hμ.le
  have hA : 0 < A := sub_pos.mpr huS
  have hL : 0 < A/2 := by positivity
  have hL1 : v-u = A/2 := by dsimp [v,A]; ring
  have hL2 : S-v = A/2 := by dsimp [v,A]; ring
  have huv : u ≤ v := by dsimp [v]; linarith only [huS]
  have hvS : v < S := by dsimp [v]; linarith only [huS]
  have hvT : v < T := hvS.trans hST
  have hQ : 0 ≤ Q := by dsimp [Q,H,R]; positivity
  have hH2 : H^2 = C := Real.sq_sqrt (zero_le_one.trans hC)
  have hshell (t : ℝ) (ht : t ∈ Ico 0 S) (k : ℕ) :
      defectShell μ Z t k ≤ H*(r^k/(S-t)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
      (show 0 ≤ H*(r^k/(S-t)) from mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (pow_nonneg hr.le _) (sub_nonneg.mpr ht.2.le)))
    rw [mul_pow,hH2]
    exact (defectShell_sq_le_tail hμ.le hμ1.le Z t k).trans (hB t ht k)
  have hI (k : ℕ) (hk : j ≤ k) :
      (∫ t in u..v, (defectShell μ Z t k)^2) ≤ Q*μ^k := by
    let n := k-3
    have hn3 : n+3 = k := by dsimp [n]; omega
    have hn1 : j-2 ≤ n+1 := by dsimp [n]; omega
    have hn2 : j-2 ≤ n+2 := by dsimp [n]; omega
    let p := r^(n+1)
    let U := H*(p/(A/2))
    have hp : 0 < p := pow_pos hr _
    have hU : 0 ≤ U := by dsimp [U,H]; positivity
    have hpow1 : r^(n+2) = r*p := by dsimp [p]; rw [pow_succ]; ring
    have hpow2 : r^(n+3) = r^2*p := by rw [show n+3=(n+2)+1 by omega,pow_succ,hpow1]; ring
    have hCold (t : ℝ) (ht : t ∈ Icc u v) : defectShell μ Z t (n+1) ≤ U := by
      have hh := hshell t ⟨hu.trans ht.1,ht.2.trans_lt hvS⟩ (n+1)
      change defectShell μ Z t (n+1) ≤ H*(p/(S-t)) at hh
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      apply div_le_div_of_nonneg_left hp.le hL
      linarith only [ht.2,hL2]
    have hOld (t : ℝ) (ht : t ∈ Icc u v) : 0 ≤ defectShell μ Z t (n+1) := by
      unfold defectShell
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (pow_nonneg hr.le _))
        (hSign _ hn1 _ ht)
    have hMid : 0 ≤ defectShell μ Z v (n+2) := by
      unfold defectShell
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (pow_nonneg hr.le _))
        (hSign _ hn2 _ ⟨huv,le_rfl⟩)
    have hrec := physical_preMacro_l2_recurrence hμ.le hμ1.le hZ hu huv hvT n
      hU hOld hMid hCold
    change (∫ t in u..v, (defectShell μ Z t (n+3))^2) ≤
      r^(n+2)*defectShell μ Z u (n+2)+
      r*Real.sqrt (((v-u)*U)*(r^(n+1)*defectTail μ Z v (n+2)/2)) at hrec
    rw [hpow1,hL1] at hrec
    have hP := hshell u ⟨hu,huS⟩ (n+2)
    rw [hpow1] at hP
    have hBd := hB v ⟨hu.trans huv,hvS⟩ (n+2)
    rw [hpow1,hL2] at hBd
    have he := defect_cold_midpoint_shell_arithmetic hr hp hA hC hP hBd hrec
    change (∫ t in u..v, (defectShell μ Z t (n+3))^2) ≤ Q*(r^2*p)^2 at he
    rw [←hpow2,←pow_mul,Nat.mul_comm (n+3) 2,pow_mul,hr2,hn3] at he
    exact he
  have hmon (t : ℝ) (ht : t ∈ Icc u v) : defectTail μ Z u j ≤ defectTail μ Z t j := by
    let n := j-1
    have hn : n+1 = j := by dsimp [n]; omega
    have hn' : j-2 ≤ n := by dsimp [n]; omega
    have he := physical_suffix_flux_identity hμ.le hμ1.le hZ hu ht.1 (ht.2.trans_lt hvT) n
    rw [hn] at he
    have hh : 0 ≤ ∫ s in u..t, 2*(-Z s n)*(r^j*Z s j)^2 :=
      intervalIntegral.integral_nonneg ht.1 (fun s hs =>
        mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr
          (hSign n hn' s ⟨hs.1,hs.2.trans ht.2⟩))) (sq_nonneg _))
    unfold defectTail
    linarith only [he,hh]
  have hsum := defectTail_bound_of_integrated_shells hμ.le hμ1 hZ hu huv hvT j hmon hQ hI
  rw [hL1] at hsum
  have hden := sub_pos.mpr hμ1
  have hh : defectTail μ Z u j ≤ ((1-μ)⁻¹*(Q*μ^j))/(A/2) := by
    apply (le_div_iff₀ hL).2
    rwa [mul_comm]
  convert hh using 1
  have he : μ^j = (r^j)^2 := by rw [←pow_mul,Nat.mul_comm j 2,pow_mul,hr2]
  rw [he]
  dsimp only [Q,H,R]
  rw [hr2]
  change (6/(μ*(1-μ)))*(Real.sqrt C * Real.sqrt (Real.sqrt C))*(r^j/A)^2 = _
  field_simp [hA.ne',hμ.ne',hden.ne']
  ring

end Obukhov
