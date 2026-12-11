import Obukhov.PositiveAgeContinuation
import Obukhov.TerminalLateExposure

open Set Filter MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

theorem normalized_l2_on_short_window {μ T a b A C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hA : 0 < A) (hlen : b-a ≤ A) (hC : 1 ≤ C)
    (hB : ∀ t ∈ Icc a b, ∀ j : ℕ, defectTail μ Z t j ≤ C*((Real.sqrt μ)^j/A)^2)
    (j : ℕ) (hj : 4 ≤ j) :
    (∫ t in a..b, (defectShell μ Z t j)^2) ≤
      (3*(Real.sqrt C*Real.sqrt (Real.sqrt C))/(μ*A))*μ^j := by
  let r := Real.sqrt μ
  let k := j-4
  let p := r^(k+2)
  let H := Real.sqrt C
  let R := Real.sqrt H
  let U := H*p/A
  let D := C*(r*p/A)^2
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr2 : r^2 = μ := Real.sq_sqrt hμ.le
  have hp : 0 < p := pow_pos hr _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hH1 : 1 ≤ H := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hC
  have hR1 : 1 ≤ R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH1
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hH2 : H^2 = C := Real.sq_sqrt hC0
  have hR2 : R^2 = H := Real.sq_sqrt hH0
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk4 : k+4 = j := by dsimp [k]; omega
  have hr3 : r^(k+3) = r*p := by dsimp [p]; rw [pow_succ]; ring
  have hr4 : r^(k+4) = r^2*p := by rw [show k+4=(k+3)+1 by omega,pow_succ,hr3]; ring
  have hcoord (t : ℝ) (ht : t ∈ Icc a b) (l : ℕ) :
      |defectShell μ Z t l| ≤ H*(r^l/A) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [sq_abs,mul_pow,hH2]
    exact (defectShell_sq_le_tail hμ.le hμ1 Z t l).trans (hB t ht l)
  have hUcap (t : ℝ) (ht : t ∈ Icc a b) : |defectShell μ Z t (k+2)| ≤ U :=
    (hcoord t ht (k+2)).trans_eq (by dsimp [U,p]; ring)
  have hDcap (t : ℝ) (ht : t ∈ Icc a b) : defectTail μ Z t (k+3) ≤ D := by
    have hh := hB t ht (k+3)
    rwa [hr3] at hh
  have hrec := physical_l2_recurrence_all_signs hμ.le hμ1 hZ ha hab hb k hU hUcap hDcap
  change (∫ t in a..b, (defectShell μ Z t (k+4))^2) ≤
    r^(k+3)*(defectShell μ Z a (k+3)-defectShell μ Z b (k+3)) +
    r*Real.sqrt (((b-a)*U)*(p*(D-(defectTail μ Z a (k+3)+defectTail μ Z b (k+3))/2))) at hrec
  rw [hr3] at hrec
  have hsource : (r*p)*(defectShell μ Z a (k+3)-defectShell μ Z b (k+3)) ≤
      2*H*(r*p)^2/A := by
    have hca := (hcoord a (left_mem_Icc.mpr hab) (k+3))
    have hcb := (hcoord b (right_mem_Icc.mpr hab) (k+3))
    rw [hr3] at hca hcb
    have hla := (le_abs_self _).trans hca
    have hlb := (neg_le_abs _).trans hcb
    exact (mul_le_mul_of_nonneg_left (add_le_add hla hlb)
      (mul_nonneg hr.le hp.le)).trans_eq (by ring)
  have hBnon (t : ℝ) : 0 ≤ defectTail μ Z t (k+3) := by
    rw [defectTail_eq_tsum hμ.le]
    exact tsum_nonneg fun _ => sq_nonneg _
  have hfirst : (b-a)*U ≤ H*p :=
    (mul_le_mul_of_nonneg_right hlen hU).trans_eq (by dsimp [U]; field_simp [hA.ne'])
  have hsecond : p*(D-(defectTail μ Z a (k+3)+defectTail μ Z b (k+3))/2) ≤ p*D :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (add_nonneg (hBnon _) (hBnon _))
      (by norm_num))) hp.le
  have hsecond0 : 0 ≤ p*(D-(defectTail μ Z a (k+3)+defectTail μ Z b (k+3))/2) := by
    apply mul_nonneg hp.le
    linarith only [hDcap a (left_mem_Icc.mpr hab), hDcap b (right_mem_Icc.mpr hab)]
  have hrhs : (H*p)*(p*D) = (H*R*r*p^2/A)^2 := by
    dsimp only [D]
    simp only [div_pow,mul_pow,hR2,hH2]
    ring
  have hprod := (mul_le_mul hfirst hsecond hsecond0 (mul_nonneg hH0 hp.le)).trans_eq hrhs
  have hsqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (by positivity : 0 ≤ H*R*r*p^2/A)] at hsqrt
  have he := hrec.trans (add_le_add hsource (mul_le_mul_of_nonneg_left hsqrt hr.le))
  have hHle : H ≤ H*R := by nlinarith only [mul_nonneg hH0 (sub_nonneg.mpr hR1)]
  have hsm := mul_le_mul_of_nonneg_right hHle (show 0 ≤ 2*(r*p)^2/A by positivity)
  have hQ : 2*H*(r*p)^2/A+r*(H*R*r*p^2/A) ≤
      (3*(H*R)/(r^2*A))*(r^(k+4))^2 := by
    rw [hr4]
    have heq : (3*(H*R)/(r^2*A))*(r^2*p)^2 =
        H*R*(2*(r*p)^2/A)+r*(H*R*r*p^2/A) := by
      field_simp [hr.ne',hA.ne']
      ring
    rw [heq]
    convert (add_le_add_right hsm (r*(H*R*r*p^2/A))) using 1
    ring
  have htotal := he.trans hQ
  rw [←pow_mul,Nat.mul_comm (k+4) 2,pow_mul,hr2,hk4] at htotal
  exact htotal


set_option maxHeartbeats 2400000 in
/-- There is also an integrated negative-exposure continuation criterion:
the short averaging interval is taken before the target time, since
negative predecessor exposure controls forward growth of the suffix. -/
theorem extend_of_negative_age_exposure_bound {μ T s K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hAge : ∀ u ∈ Ico s T, ∀ j : ℕ,
      (∫ t in u..u+3*(T-u)/4, negPart (Z t) j) ≤ K) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  let r := Real.sqrt μ
  let m := (s+T)/2
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let Ko : ℝ := 3*Real.exp (2*K)/(μ*(1-μ))
  have hmT : m < T := by dsimp [m]; linarith only [hs.2]
  have hEarly : ContinuousOn Z (Icc s m) := fun t ht =>
    ((hZ t ⟨hs.1.trans ht.1,ht.2.trans_lt hmT⟩).mono
      (show Icc s m ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hmT⟩)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hEarly
  let K₀ := max Ko (max (T^2*M^2) (T^2*D^2/μ^3))
  have hKo : 0 ≤ Ko := div_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
    (mul_nonneg hμ.le (sub_nonneg.mpr hμ1.le))
  refine extend_of_proper_cone_feedback (K₀ := K₀) hμ hμ1 hs hKo hZ ?_
  intro S hS u hu j
  have hScont : ContinuousOn Z (Icc s S) := fun t ht =>
    ((hZ t ⟨hs.1.trans ht.1,ht.2.trans_lt hS.2⟩).mono
      (show Icc s S ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
  obtain ⟨_,hSup⟩ := proper_cone_sup_controls hμ.le hμ1.le hS.1 hScont
  let C := max 1 (properConeSup μ s S Z)
  let A := S-u
  let a := u-A
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hA : 0 < A := sub_pos.mpr hu.2
  have hu0 := hs.1.trans hu.1
  have huT := hu.2.trans hS.2
  have hT : 0 < T := hu0.trans_lt huT
  have hA2 : A^2 ≤ T^2 :=
    pow_le_pow_left₀ hA.le (by dsimp [A]; linarith [hS.2,hu0]) 2
  have htnon : 0 ≤ frozenTailEnergy μ j (Z u) := tsum_nonneg fun _ => by positivity
  by_cases ha : s ≤ a
  · by_cases hj : 4 ≤ j
    · have hau : a ≤ u := by dsimp [a]; linarith
      have ha0 := hs.1.trans ha
      have hlen : u-a = A := by dsimp [a]; ring
      have hB (t : ℝ) (ht : t ∈ Icc a u) (k : ℕ) :
          defectTail μ Z t k ≤ C*((Real.sqrt μ)^k/A)^2 := by
        have hh : defectTail μ Z t k ≤ C*((Real.sqrt μ)^k/(S-t))^2 :=
          (physical_tail_le_cone_iff hμ (ht.2.trans_lt hu.2) (Z t) k).2
          ((hSup t ⟨ha.trans ht.1,ht.2.trans_lt hu.2⟩ k).trans (le_max_right _ _))
        have hd : A ≤ S-t := sub_le_sub_left ht.2 _
        have hq : (r^k)/(S-t) ≤ r^k/A :=
          div_le_div_of_nonneg_left (by positivity) hA hd
        exact hh.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (pow_nonneg (Real.sqrt_nonneg μ) _) (hA.le.trans hd)) hq 2) hC0)
      let Q := 3*(Real.sqrt C*Real.sqrt (Real.sqrt C))/(μ*A)
      have hQ : 0 ≤ Q := by dsimp [Q]; positivity
      have hI (k : ℕ) (hk : j ≤ k) : (∫ t in a..u,(defectShell μ Z t k)^2) ≤ Q*μ^k :=
        normalized_l2_on_short_window hμ hμ1.le hZ ha0 hau huT hA hlen.le hC hB k (hj.trans hk)
      have hlow (t : ℝ) (ht : t ∈ Icc a u) :
          Real.exp (-2*K)*defectTail μ Z u j ≤ defectTail μ Z t j := by
        let k := j-1
        have hk : k+1 = j := by dsimp [k]; omega
        let b := a+3*(T-a)/4
        have hbu : u ≤ b := by dsimp [b,a,A]; linarith only [hu.2,hS.2]
        have hbT : b < T := by dsimp [b]; linarith only [hau,huT]
        have hZc : ContinuousOn Z (Icc a b) := fun t ht =>
          ((hZ t ⟨ha0.trans ht.1,ht.2.trans_lt hbT⟩).mono
            (show Icc a b ⊆ Ico 0 T from fun _ hv => ⟨ha0.trans hv.1,hv.2.trans_lt hbT⟩)).continuousWithinAt
        have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
        have hnc : ContinuousOn (fun t => negPart (Z t) k) (Icc a b) :=
          hmax.comp_continuousOn ((((coord k).continuous.comp_continuousOn hZc).neg).prodMk continuousOn_const)
        have hInt : (∫ w in t..u, negPart (Z w) k) ≤ K :=
          (intervalIntegral.integral_mono_interval (μ := volume) ht.1 ht.2 hbu
          (Eventually.of_forall (fun _ => le_max_right _ _))
          (hnc.intervalIntegrable_of_Icc (hau.trans hbu))).trans
          (hAge a ⟨ha,hau.trans_lt huT⟩ k)
        have hf := frozenTailEnergy_le_late_exposure hμ.le hμ1.le hZ
          (ha0.trans ht.1) ht.2 huT k
        rw [hk] at hf
        have hn : 0 ≤ frozenTailEnergy μ j (Z t) := tsum_nonneg fun _ => by positivity
        have hExp := Real.exp_le_exp.mpr (show
          2*(∫ w in t..u, negPart (Z w) k) ≤ 2*K from
            mul_le_mul_of_nonneg_left hInt (by norm_num))
        have hh := hf.trans (mul_le_mul_of_nonneg_left hExp hn)
        change Real.exp (-2*K)*(μ^j*frozenTailEnergy μ j (Z u)) ≤ μ^j*frozenTailEnergy μ j (Z t)
        have he : Real.exp (-2*K)*(frozenTailEnergy μ j (Z t)*Real.exp (2*K)) =
            frozenTailEnergy μ j (Z t) := by
          rw [show (-2:ℝ)*K = -(2*K) by ring,mul_left_comm,←Real.exp_add,neg_add_cancel,
            Real.exp_zero,mul_one]
        have hf' := (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)).trans_eq he
        calc
          _ = μ^j*(Real.exp (-2*K)*frozenTailEnergy μ j (Z u)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hf' (pow_nonneg hμ.le j)
      have hsum := scalar_bound_of_integrated_shells hμ.le hμ1 hZ ha0 hau huT j hlow hQ hI
      rw [hlen] at hsum
      have hden : 0 < A*Real.exp (-2*K) := mul_pos hA (Real.exp_pos _)
      have hh : defectTail μ Z u j ≤ ((1-μ)⁻¹*(Q*μ^j))/(A*Real.exp (-2*K)) := by
        apply (le_div_iff₀ hden).2
        simpa only [mul_assoc,mul_left_comm,mul_comm] using hsum
      have he : μ^j = (r^j)^2 := by rw [←pow_mul,Nat.mul_comm j 2,pow_mul,Real.sq_sqrt hμ.le]
      rw [he, show (-2:ℝ)*K = -(2*K) by ring, Real.exp_neg] at hh
      have heq : ((1-μ)⁻¹*(Q*(r^j)^2))/(A*(Real.exp (2*K))⁻¹) =
          Ko*(Real.sqrt C*Real.sqrt (Real.sqrt C))*(r^j/A)^2 := by
        dsimp [Q,Ko]
        field_simp [hA.ne',hμ.ne',ne_of_gt (sub_pos.mpr hμ1),(Real.exp_pos (2*K)).ne']
      rw [heq, sqrt_mul_sqrt_sqrt_eq_three_quarter hC0] at hh
      have hc : properConeTail μ S Z u j ≤ Ko*C^(3/4:ℝ) :=
        (physical_tail_le_cone_iff hμ hu.2 (Z u) j).1 hh
      by_cases hSup1 : 1 ≤ properConeSup μ s S Z
      · rw [show C = properConeSup μ s S Z from max_eq_right hSup1] at hc
        exact hc.trans (le_max_right _ _)
      · rw [show C = 1 from max_eq_left (le_of_not_ge hSup1), Real.one_rpow, mul_one] at hc
        exact hc.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hcap : μ^j*frozenTailEnergy μ j (Z u) ≤ D^2 := by
        have hh := frozenTailEnergy_physical_remainder hμ.le hμ1.le j (Z u)
        rw [terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨hu0,huT⟩] at hh
        exact hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun n _ =>
          mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))))
      have he : frozenTailEnergy μ j (Z u) ≤ D^2/μ^3 := by
        apply (le_div_iff₀ (pow_pos hμ _)).2
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hμ.le hμ1.le (by omega)) htnon).trans hcap
      change A^2*frozenTailEnergy μ j (Z u) ≤ _
      exact ((mul_le_mul hA2 he htnon (sq_nonneg T)).trans_eq (by ring)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · have hum : u ≤ m := by dsimp [a,A,m] at *; linarith only [lt_of_not_ge ha,hS.2]
    have htail : frozenTailEnergy μ j (Z u) ≤ ‖Z u‖^2 := by
      refine (frozenTailEnergy_le_critical_tail hμ.le hμ1.le j (Z u)).trans ?_
      rw [norm_sq_eq_tsum]
      have he := (summable_sq (Z u)).sum_add_tsum_nat_add j
      simp_rw [Nat.add_comm _ j] at he
      linarith only [he, Finset.sum_nonneg (fun k (_ : k ∈ Finset.range j) =>
        sq_nonneg (Z u k))]
    have hh := htail.trans (pow_le_pow_left₀ (norm_nonneg _) (hM u ⟨hu.1,hum⟩) 2)
    change A^2*frozenTailEnergy μ j (Z u) ≤ _
    exact (mul_le_mul hA2 hh htnon (sq_nonneg T)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))

end Obukhov
