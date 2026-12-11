import Obukhov.SignedMargin
import Obukhov.PositiveAgeBound
import Obukhov.FlipSuccessorPressure

open Set Filter MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

private theorem margin_select {a b K : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hK : (∫ t in a..b, f t) ≤ K) :
    ∃ t ∈ Icc a b, f t ≤ K/(b-a) := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a b).Nonempty from ⟨a,left_mem_Icc.mpr hab.le⟩) hc
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ => f t) volume a b)
    (hc.intervalIntegrable_of_Icc hab.le) (fun u hu => hm hu)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
  exact ⟨t,ht,(le_div_iff₀ (sub_pos.mpr hab)).2 (hh.trans hK)⟩

/-- Pressure of a shell on the central interval is paid for by negative
predecessor load on the leading margin, positive predecessor load on
the trailing margin, and the two signed second-predecessor budgets.
The endpoint choices use only integrals, not pointwise amplitude caps. -/
theorem upstream_square_pressure_of_signed_margins {μ T a l v b Eneg Epos Kneg Kpos : ℝ}
    (hμ : 0 ≤ μ) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hal : a < l) (hlv : l ≤ v) (hvb : v < b) (hb : b < T) (k : ℕ)
    (hEn : (∫ t in a..l, negPart (Z t) (k+1)) ≤ Eneg)
    (hEp : (∫ t in v..b, shellPos (Z t) (k+1)) ≤ Epos)
    (hKn : (∫ t in a..b, negPart (Z t) k) ≤ Kneg)
    (hKp : (∫ t in a..b, shellPos (Z t) k) ≤ Kpos) :
    μ*(∫ t in l..v, (Z t (k+2))^2) ≤
      Real.exp Kpos*(Epos/(b-v)+Real.exp Kneg*(Eneg/(l-a))) := by
  have hab := hal.le.trans (hlv.trans hvb.le)
  have hD (t : ℝ) (ht : t ∈ Icc a b) :=
    (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩)
  have hc : ContinuousOn Z (Icc a b) := fun t ht => (hD t ht).continuousWithinAt
  have hz (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc a b) :=
    (coord j).continuous.comp_continuousOn hc
  have hp (j : ℕ) := continuousOn_shellPos hc j
  have hn (j : ℕ) : ContinuousOn (fun t => negPart (Z t) j) (Icc a b) := by
    have hm : Continuous (fun xy : ℝ × ℝ => max xy.1 xy.2) := continuous_fst.max continuous_snd
    exact hm.comp_continuousOn ((hz j).neg.prodMk continuousOn_const)
  obtain ⟨a',ha',haval⟩ := margin_select hal
    ((hn (k+1)).mono (Icc_subset_Icc_right (hlv.trans hvb.le))) hEn
  obtain ⟨b',hb',hbval⟩ := margin_select hvb
    ((hp (k+1)).mono (Icc_subset_Icc_left (hal.le.trans hlv))) hEp
  have ha'b' := ha'.2.trans (hlv.trans hb'.1)
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'.1 hb'.2
  have hpos' : (∫ t in a'..b', shellPos (Z t) k) ≤ Kpos :=
    (intervalIntegral.integral_mono_interval (μ := volume) ha'.1 ha'b' hb'.2
      (Eventually.of_forall (fun _ => le_max_right _ _))
      ((hp k).intervalIntegrable_of_Icc hab)).trans hKp
  have hneg' : (∫ t in a'..b', negPart (Z t) k) ≤ Kneg :=
    (intervalIntegral.integral_mono_interval (μ := volume) ha'.1 ha'b' hb'.2
      (Eventually.of_forall (fun _ => le_max_right _ _))
      ((hn k).intervalIntegrable_of_Icc hab)).trans hKn
  have hh := signed_margin_integral (μ := μ) (Kp := Kpos) (Kn := Kneg)
    (y := fun t => Z t (k+1)) (c := fun t => Z t k) (v := fun t => Z t (k+2))
    ha'b' hμ ((hz k).mono hsub) ((hz (k+2)).mono hsub) ((hz (k+1)).mono hsub)
    (fun t ht => by
      have he := ((hasDerivWithinAt_coord
        ((hD t (hsub (Ioo_subset_Icc_self ht))).mono hsub) (k+1)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      simpa only [F_apply,prev_succ] using he)
    hpos' hneg'
  have hi := intervalIntegral.integral_mono_interval (μ := volume) ha'.2 hlv hb'.1
    (Eventually.of_forall (fun t => sq_nonneg (Z t (k+2))))
    ((((hz (k+2)).pow 2).mono hsub).intervalIntegrable_of_Icc ha'b')
  exact (mul_le_mul_of_nonneg_left hi hμ).trans (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add hbval (mul_le_mul_of_nonneg_left haval (Real.exp_nonneg _))) (Real.exp_nonneg _)))


set_option maxHeartbeats 1800000 in
/-- The large remote flip cannot be supplied by an isolated narrow
pressure pulse alone: one of its two older shells must already carry
large, chronologically signed linear exposure on a wider age window. -/
theorem nonextendible_remote_flip_forces_upstream_load {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ u ∈ Ico s T, ∃ k ≥ N,
      let δ := T-u
      let a := u-2*δ
      let l := u-δ
      let v := (u+T)/2
      let b := u+3*δ/4
      s ≤ a ∧
      ((K < ∫ t in a..l, negPart (Z t) (k+1)) ∨
       (K < ∫ t in v..b, shellPos (Z t) (k+1)) ∨
       (K < ∫ t in a..b, negPart (Z t) k) ∨
       (K < ∫ t in a..b, shellPos (Z t) k)) := by
  let s' := (s+2*T)/3
  have hsS : s ≤ s' := by dsimp [s']; linarith only [hs.2]
  have hs'T : s' < T := by dsimp [s']; linarith only [hs.2]
  let R := Real.exp K*(4*K+Real.exp K*K)
  let G := 3*R/(2*μ)
  let H := 1+G
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨u,hu,j,hj,_,hneg,_⟩ :=
    nonextendible_remote_same_shell_two_sided_exposure hμ hμ1
      ⟨hs.1.trans hsS,hs'T⟩ hZ hNo (N+2) H
  let k := j-2
  let δ := T-u
  let a := u-2*δ
  let l := u-δ
  let v := (u+T)/2
  let b := u+3*δ/4
  have hk : k+2 = j := by dsimp [k]; omega
  have hδ : 0 < δ := sub_pos.mpr hu.2
  have haS : s ≤ a := by dsimp [a,δ]; have h := hu.1; dsimp [s'] at h; linarith
  have ha0 := hs.1.trans haS
  have hal : a < l := by dsimp [a,l]; linarith
  have hlu : l ≤ u := by dsimp [l]; linarith
  have huv : u ≤ v := by dsimp [v]; linarith only [hu.2]
  have hlv := hlu.trans huv
  have hvb : v < b := by dsimp [v,b,δ] at *; linarith only [hu.2]
  have hbT : b < T := by dsimp [b,δ]; linarith only [hu.2]
  refine ⟨u,⟨hsS.trans hu.1,hu.2⟩,k,(by dsimp [k]; omega),haS,?_⟩
  by_contra! hh
  obtain ⟨hEn,hEp,hKn,hKp⟩ := hh
  have hpressure := upstream_square_pressure_of_signed_margins hμ.le hZ ha0 hal hlv hvb hbT k
    hEn hEp hKn hKp
  have hla : l-a = δ := by dsimp [l,a]; ring
  have hbv : b-v = δ/4 := by dsimp [b,v,δ]; ring
  have hvl : v-l = 3*δ/2 := by dsimp [v,l,δ]; ring
  rw [hk,hbv,hla] at hpressure
  let I := ∫ t in l..v, (Z t j)^2
  change μ*I ≤ Real.exp K*(K/(δ/4)+Real.exp K*(K/δ)) at hpressure
  have hp : δ*(μ*I) ≤ R := by
    refine (mul_le_mul_of_nonneg_left hpressure hδ.le).trans_eq ?_
    dsimp [R]
    field_simp [hδ.ne']
  have hZc : ContinuousOn Z (Icc l v) := fun t ht =>
    ((hZ t ⟨(ha0.trans hal.le).trans ht.1,ht.2.trans_lt (hvb.trans hbT)⟩).mono
      (show Icc l v ⊆ Ico 0 T from fun _ hs => ⟨(ha0.trans hal.le).trans hs.1,hs.2.trans_lt (hvb.trans hbT)⟩)).continuousWithinAt
  have hjc : ContinuousOn (fun t => Z t j) (Icc l v) :=
    (coord j).continuous.comp_continuousOn hZc
  have hmax : Continuous (fun xy : ℝ × ℝ => max xy.1 xy.2) := continuous_fst.max continuous_snd
  have hn : ContinuousOn (fun t => negPart (Z t) j) (Icc l v) :=
    hmax.comp_continuousOn (hjc.neg.prodMk continuousOn_const)
  have hL : max s' (2*u-T) ≤ u := max_le hu.1 (by linarith only [hu.2])
  have hle : l ≤ max s' (2*u-T) := by
    exact (show l = 2*u-T by dsimp [l,δ]; ring).le.trans (le_max_right _ _)
  have h1 := intervalIntegral.integral_mono_interval (μ := volume) hle hL huv
    (Eventually.of_forall (fun t => show 0 ≤ negPart (Z t) j from le_max_right _ _))
    (hn.intervalIntegrable_of_Icc hlv)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hlv (hn.intervalIntegrable_of_Icc hlv)
    (hjc.abs.intervalIntegrable_of_Icc hlv)
    (fun t _ => max_le (neg_le_abs _) (abs_nonneg _))
  have hL1 : H < ∫ t in l..v, |Z t j| := hneg.trans_le (h1.trans h2)
  have hcs := weighted_integral_mul_le_sqrt (f := fun t => |Z t j|) hlv
    (continuousOn_const (c := (1:ℝ))) hjc.abs (fun _ _ => zero_le_one)
  simp only [one_mul,sq_abs,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hcs
  change (∫ t in l..v, |Z t j|) ≤ √((v-l)*I) at hcs
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hlv (fun _ _ => sq_nonneg _)
  have hsq := pow_lt_pow_left₀ (hL1.trans_le hcs) hH (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hlv) hI0), hvl] at hsq
  have hleG : (3*δ/2)*I ≤ G := by
    dsimp [G]
    apply (le_div_iff₀ (by positivity)).2
    have he := mul_le_mul_of_nonneg_left hp (show 0 ≤ (3:ℝ) by norm_num)
    nlinarith only [he]
  dsimp [H] at hsq
  nlinarith only [hsq,hleG,hG,sq_nonneg G]

end Obukhov
