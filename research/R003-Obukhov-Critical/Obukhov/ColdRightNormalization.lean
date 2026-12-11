import Obukhov.ColdRightLiouville
import Obukhov.OlderPlateauEnergy

open Set Filter
open scoped Real Topology

set_option autoImplicit false

noncomputable section
namespace Obukhov

private def coldRightScale (L : ℝ) (Z : ℝ → L2) (t : ℝ) : L2 := L⁻¹ • Z (t/L)

private lemma coldRightScale_coord (L : ℝ) (Z : ℝ → L2) (t : ℝ) (j : ℕ) :
    coldRightScale L Z t j = Z (t/L) j / L := by
  simp [coldRightScale, lp.coeFn_smul, div_eq_inv_mul]

private lemma coldRightScale_maps {L a b : ℝ} (hL : 0 < L) :
    MapsTo (fun t : ℝ => t/L) (Icc (L*a) (L*b)) (Icc a b) := by
  intro t ht
  exact ⟨(le_div_iff₀ hL).mpr (by simpa [mul_comm a L] using ht.1),
    (div_le_iff₀ hL).mpr (by simpa [mul_comm b L] using ht.2)⟩

private lemma coldRightScale_sol {μ L a b : ℝ} (hL : 0 < L) {Z : ℝ → L2}
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t) :
    ∀ t ∈ Icc (L*a) (L*b), HasDerivWithinAt (coldRightScale L Z) (F μ (coldRightScale L Z t))
      (Icc (L*a) (L*b)) t := by
  intro t ht
  have hmap := coldRightScale_maps (a := a) (b := b) hL
  have hD : HasDerivWithinAt (fun s : ℝ => s/L) L⁻¹ (Icc (L*a) (L*b)) t :=
    by simpa [one_div] using (hasDerivWithinAt_id t (Icc (L*a) (L*b))).div_const L
  have h := ((hZ (t/L) (hmap ht)).scomp t hD hmap).const_smul (L⁻¹)
  simpa [coldRightScale, Function.comp_def, F_smul, pow_two, smul_smul] using h

private lemma coldRightScale_neg_integral {L a b : ℝ} (hL : 0 < L)
    (Z : ℝ → L2) (j : ℕ) :
    (∫ t in (L*a)..(L*b), -(coldRightScale L Z t j)) = ∫ t in a..b, -(Z t j) := by
  simp only [coldRightScale_coord, ← neg_div, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div (fun t : ℝ => -(Z t j)) hL.ne', smul_eq_mul]
  simp only [mul_div_cancel_left₀ _ hL.ne']


/-- A physically saturated normalization on a cold-ahead window has bounded
successor exposure. The logarithmic one-switch budget supplies the crucial
duration bound, rather than a single-time plateau width argument. -/
theorem coldRight_saturated_window_bound {μ T a b η J L m : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hab : a < b) (ha : 0 ≤ a) (hb : b < T)
    (hη : 0 ≤ η) (hL : 0 < L) (hm : 0 < m)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (k : ℕ)
    (hSat : m ≤ (Real.sqrt μ)^(k+3)*L)
    (hV0 : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3)))
    (hStart : -(Z a (k+3)) < L)
    (hMass : (∫ t in a..b, -(Z t (k+3))) = J) (hScale : 4*L*(b-a)=J)
    (hSmall : ∀ t ∈ Icc a b, |Z t (k+4)| ≤ η)
    (hTime : μ*η^2*(b-a) < L/2)
    (hCold : max 1 (‖Z 0‖/m)*(η/L)^2 ≤ 1/16) :
    let C := max 1 (‖Z 0‖/m)
    (3/32)*μ*J ≤ C*(2*C+2*C*(Real.log C-Real.log (1/2))) := by
  let Y := coldRightScale L Z
  let A := L*a
  let B := L*b
  let w : ℝ → ℝ := fun t => -(Y t (k+2))
  let v : ℝ → ℝ := fun t => -(Y t (k+3))
  let y : ℝ → ℝ := fun t => -(Y t (k+1))
  let z : ℝ → ℝ := fun t => -(Y t (k+4))
  let e := η/L
  let C := max 1 (‖Z 0‖/m)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hAB : A ≤ B := mul_le_mul_of_nonneg_left hab.le hL.le
  have hZab : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
    fun t ht => (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (fun s hs => ⟨ha.trans hs.1,hs.2.trans_lt hb⟩)
  have hZs := coldRightScale_sol hL hZab
  have hMap := coldRightScale_maps (a := a) (b := b) hL
  have hYc : ContinuousOn Y (Icc A B) := fun t ht => (hZs t ht).continuousWithinAt
  have hvc := ((coord (k+3)).continuous.comp_continuousOn hYc).neg
  have hvs : ∀ t, v t = -(Z (t/L) (k+3)) / L := by
    intro t
    change -(coldRightScale L Z t (k+3)) = _
    rw [coldRightScale_coord,neg_div]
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
    (coldRightScale_neg_integral hL Z (k+3)).trans hMass
  have hMassLarge : B-A < ∫ t in A..B, v t := by rw [hΔ,hMass']; linarith
  have he : 0 ≤ e := div_nonneg hη hL.le
  have hz : ∀ t ∈ Icc A B, |z t| ≤ e := by
    intro t ht
    dsimp [z,Y,e]
    rw [abs_neg,coldRightScale_coord,abs_div,abs_of_pos hL]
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
  have hDw : ∀ t ∈ Icc A B, HasDerivWithinAt w (y t*w t-μ*v t^2) (Icc A B) t := by
    intro t ht
    have hd := (hasDerivWithinAt_coord (hZs t ht) (k+2)).neg
    simp only [F_apply,prev_succ] at hd
    convert hd using 1
    dsimp [w,v,y]
    ring
  have hp : ∀ r ∈ Icc A B, w r ≤ 0 → ∀ t ∈ Icc r B, w t ≤ 0 := by
    intro r hr hw t ht
    have hsub : Icc r t ⊆ Icc A B := Icc_subset_Icc hr.1 ht.2
    exact (ahead_le hμ.le ht.1 (fun u hu => (hZs u (hsub hu)).mono hsub) k).trans
      (mul_nonpos_of_nonpos_of_nonneg hw (Real.exp_pos _).le)
  obtain ⟨c,d,hAc,hcd,hdB,hActive,hcost⟩ :=
    older_active_subinterval (v := v) (w := w) (z := z) hμ.le hAB he hvc hV hStart' hMassLarge hz
      heTime hD (fun r hr hw => hp r hr hw.le)
  have hsub : Icc c d ⊆ Icc A B := Icc_subset_Icc hAc hdB
  have hVmass : 3*J/4 ≤ ∫ t in c..d, v t := by rw [hMass',hΔ] at hcost; linarith
  have hCap (t : ℝ) (ht : t ∈ Icc c d) (j : ℕ) (hj : j ≤ k+3) : |Y t j| ≤ C := by
    have ht' := hMap (hsub ht)
    have hTb : t/L ∈ Ico 0 T := ⟨ha.trans ht'.1,ht'.2.trans_lt hb⟩
    have heq : k+3-(k+3-j)=j := by omega
    have h := older_plateau_energy_depth hμ hμ1 hZ hTb
      (d := k+3-j) (k := k+3) (by omega) hm hL hSat
    rw [heq] at h
    have hpow : (Real.sqrt μ)^(k+3-j) ≤ 1 := by
      apply pow_le_one₀ (Real.sqrt_nonneg _)
      simpa using Real.sqrt_le_sqrt hμ1
    have hMul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ ‖Z 0‖/m from div_nonneg (norm_nonneg _) hm.le)
    dsimp [Y]
    rw [coldRightScale_coord,abs_div,abs_of_pos hL]
    exact h.trans (hMul.trans (by simp [C]))
  have hAbsW : ∀ t ∈ Icc c d, |w t| ≤ C := fun t ht => by
    simpa [w] using hCap t ht (k+2) (by omega)
  have hAbsY : ∀ t ∈ Icc c d, |y t| ≤ C := fun t ht => by
    simpa [y] using hCap t ht (k+1) (by omega)
  have hVupper : ∀ t ∈ Icc c d, v t ≤ C := fun t ht =>
    (neg_le_abs _).trans (hCap t ht (k+3) le_rfl)
  have hSlope : μ/8 ≤ μ*(1/2)^2-C*μ*e^2/(1/2) := by
    change C*e^2 ≤ 1/16 at hCold
    nlinarith only [mul_le_mul_of_nonneg_left hCold hμ.le]
  have hBudget := coldRight_persistent_mass_budget (α := 1/2) hμ.le hcd (by norm_num) hC he
    ((show 0 ≤ μ/8 by positivity).trans hSlope) hActive hVupper hAbsW
    (fun r hr hw t ht => hp r (hsub hr) hw t ⟨ht.1,ht.2.trans hdB⟩)
    hAbsY (fun t ht => hz t (hsub ht)) (fun t ht => (hD t (hsub ht)).mono hsub)
    (fun t ht => (hDw t (hsub ht)).mono hsub)
  have hI0 : 0 ≤ ∫ t in c..d, v t := (by linarith : 0 ≤ 3*J/4).trans hVmass
  have hLower := (mul_le_mul_of_nonneg_left hVmass (show 0 ≤ μ/8 by positivity)).trans
    (mul_le_mul_of_nonneg_right hSlope hI0)
  dsimp [C] at hBudget ⊢
  linarith only [hLower,hBudget]


/-- Any sequence of cold windows with growing successor exposure and
vanishing normalized leak is asymptotically sub-physical-energy-scale. -/
theorem coldRight_normalization_tendsto_zero {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (a b η J L : ℕ → ℝ) (k : ℕ → ℕ)
    (hI : ∀ n, 0 ≤ a n ∧ a n < b n ∧ b n < T ∧ 0 ≤ η n ∧ 0 < L n)
    (hV0 : ∀ n, ∀ t ∈ Icc (a n) (b n), 0 ≤ -(Z t (k n+3)))
    (hStart : ∀ n, -(Z (a n) (k n+3)) < L n)
    (hMass : ∀ n, (∫ t in (a n)..(b n), -(Z t (k n+3))) = J n)
    (hScale : ∀ n, 4*L n*(b n-a n)=J n)
    (hSmall : ∀ n, ∀ t ∈ Icc (a n) (b n), |Z t (k n+4)| ≤ η n)
    (hTime : ∀ n, μ*(η n)^2*(b n-a n) < L n/2)
    (hJ : Tendsto J atTop atTop)
    (he : Tendsto (fun n => η n/L n) atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt μ)^(k n+3)*L n) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall (fun n => hc.trans_le
      (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hI n).2.2.2.2.le))
  · intro m hm
    let C := max 1 (‖Z 0‖/m)
    let D := C*(2*C+2*C*(Real.log C-Real.log (1/2)))
    let K := D/((3/32)*μ)
    have hco : 0 < (3/32)*μ := mul_pos (by norm_num) hμ
    have hLarge : ∀ᶠ n in atTop, K < J n :=
      (tendsto_atTop.1 hJ (K+1)).mono fun n hn => by linarith
    have hclose : Tendsto (fun n => C*(η n/L n)^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using (he.pow 2).const_mul C
    have hsmall : ∀ᶠ n in atTop, C*(η n/L n)^2 < 1/16 :=
      hclose.eventually (eventually_lt_nhds (by norm_num))
    filter_upwards [hLarge,hsmall] with n hn hc
    by_contra! hSat
    obtain ⟨ha,hab,hb,hη,hL⟩ := hI n
    have h := coldRight_saturated_window_bound hμ hμ1 hab ha hb hη hL hm hZ (k n)
      hSat (hV0 n) (hStart n) (hMass n) (hScale n) (hSmall n) (hTime n) hc.le
    change (3/32)*μ*J n ≤ D at h
    have hh := (div_lt_iff₀ hco).mp hn
    nlinarith only [h,hh]

end Obukhov

