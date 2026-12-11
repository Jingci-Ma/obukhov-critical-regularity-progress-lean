import Obukhov.OlderExposure
import Obukhov.PhysicalExposureTime

/-!
# Iterating the negative-pair angle on relatively depleted windows

On a fixed interval, if the next shell is small relative to the active
negative amplitude, its angular leakage is proportional to exposure, not to
duration. Each depleted pair induces a two-shell exposure recurrence.
-/
open Set MeasureTheory
open scoped Real BigOperators
noncomputable section
namespace Obukhov

private lemma depletion_coeff_bounds {r y x : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (hx : 0 < x) :
    0 ≤ olderAngleCoeff r y x ∧ olderAngleCoeff r y x ≤ 1/2 := by
  have hden : 0 < y^2+(r*x)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  unfold olderAngleCoeff
  refine ⟨by positivity, (div_le_iff₀ hden).2 ?_⟩
  nlinarith only [sq_nonneg (y-r*x)]

private lemma depletion_angle_rate {μ x y z w ε : ℝ} (hμ : 0 < μ) (hx : 0 < x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : |w| ≤ ε*x) :
    (Real.sqrt μ-μ*ε^2/2)*x - z/2 ≤
      Real.sqrt μ*x - olderAngleCoeff (Real.sqrt μ) y x*z -
        olderAngleCoeff (Real.sqrt μ) y x*μ*w^2/x := by
  let r := Real.sqrt μ
  let χ := olderAngleCoeff r y x
  obtain ⟨hχ0,hχ⟩ := depletion_coeff_bounds (Real.sqrt_pos.mpr hμ) hy hx
  have hZ : χ*z ≤ z/2 := by
    have hh := mul_le_mul_of_nonneg_right hχ hz
    dsimp [χ,r]; linarith
  have hW : w^2/x ≤ ε^2*x := by
    apply (div_le_iff₀ hx).2
    have h := pow_le_pow_left₀ (abs_nonneg w) hw 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hLeak : χ*μ*w^2/x ≤ (μ*ε^2/2)*x := by
    calc
      _ = χ*(μ*(w^2/x)) := by ring
      _ ≤ (1/2)*(μ*(w^2/x)) :=
        mul_le_mul_of_nonneg_right hχ (by positivity)
      _ ≤ (1/2)*(μ*(ε^2*x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hμ.le) (by norm_num)
      _ = _ := by ring
  dsimp [χ,r] at hZ hLeak
  linarith only [hZ,hLeak]

/-- Scalar angle bound with a relative (rather than absolute) forward leak. -/
theorem depleted_pair_angle_sharp_scalar {μ a b ε : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {x y z w : ℝ → ℝ} (hX : Continuous x) (hY : Continuous y) (hZ : Continuous z)
    (hx : ∀ t ∈ Icc a b, 0 < x t) (hy : ∀ t ∈ Icc a b, 0 ≤ y t)
    (hz : ∀ t ∈ Icc a b, 0 ≤ z t) (hw : ∀ t ∈ Icc a b, |w t| ≤ ε*x t)
    (hdy : ∀ t ∈ Icc a b, HasDerivWithinAt y (z t*y t-μ*x t^2) (Icc a b) t)
    (hdx : ∀ t ∈ Icc a b, HasDerivWithinAt x (y t*x t-μ*w t^2) (Icc a b) t) :
    (2*Real.sqrt μ-μ*ε^2)*(∫ t in a..b, x t) ≤
      2*Real.arctan (y a/(Real.sqrt μ*x a)) + (∫ t in a..b, z t) := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  let θ : ℝ → ℝ := fun t => -Real.arctan (y t/(r*x t))
  let J : ℝ → ℝ := fun t => ∫ u in a..t, x u
  let L : ℝ → ℝ := fun t => ∫ u in a..t, z u
  let C := r-μ*ε^2/2
  let g : ℝ → ℝ := fun t => C*J t-L t/2-θ t
  have hθc : ContinuousOn θ (Icc a b) := by
    have hdiv := hY.continuousOn.div (continuousOn_const.mul hX.continuousOn)
      (fun t ht => (mul_pos hr (hx t ht)).ne')
    exact (Real.continuous_arctan.comp_continuousOn hdiv).neg
  have hJ : ∀ t, HasDerivAt J (x t) t := fun t =>
    (hX.integral_hasStrictDerivAt a t).hasDerivAt
  have hL : ∀ t, HasDerivAt L (z t) t := fun t =>
    (hZ.integral_hasStrictDerivAt a t).hasDerivAt
  have hJc := continuous_iff_continuousAt.mpr fun t => (hJ t).continuousAt
  have hLc := continuous_iff_continuousAt.mpr fun t => (hL t).continuousAt
  have hgc : ContinuousOn g (Icc a b) :=
    ((continuousOn_const.mul hJc.continuousOn).sub (hLc.continuousOn.div_const 2)).sub hθc
  let G := fun t => C*x t-z t/2-
      (r*x t-olderAngleCoeff r (y t) (x t)*z t-
      olderAngleCoeff r (y t) (x t)*μ*w t^2/x t)
  have hgd : ∀ t ∈ Ico a b, HasDerivWithinAt g (G t) (Ici t) t := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hθ := older_angle_deriv hμ (hx t ht') (hdy t ht') (hdx t ht')
    have h := (((hJ t).const_mul C).hasDerivWithinAt.sub
      ((hL t).div_const 2).hasDerivWithinAt).sub hθ
    exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hle := image_le_of_deriv_right_le_deriv_boundary hgc hgd
    (B := fun _ => g a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have hl := depletion_angle_rate hμ (hx t ht') (hy t ht') (hz t ht') (hw t ht')
      dsimp [G,C,r]
      linarith) (right_mem_Icc.2 hab)
  have hθa : θ a = -Real.arctan (y a/(Real.sqrt μ*x a)) := rfl
  have hθb : θ b ≤ 0 :=
    neg_nonpos.mpr (Real.arctan_nonneg.mpr
      (div_nonneg (hy b (right_mem_Icc.2 hab)) (mul_nonneg hr.le (hx b (right_mem_Icc.2 hab)).le)))
  have hga : g a = -θ a := by simp [g,J,L]
  rw [hga] at hle
  dsimp [g,C,J,L,r] at hle
  nlinarith only [hle,hθa,hθb]

/-- A single depleted pair charges exposure to its second older shell. The
forward shell may have either sign. -/
theorem depleted_pair_angle_sharp {μ a b ε : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (hx : ∀ t ∈ Icc a b, 0 < -(Z t (k+2)))
    (hy : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+1))) (hz : ∀ t ∈ Icc a b, 0 ≤ -(Z t k))
    (hw : ∀ t ∈ Icc a b, |Z t (k+3)| ≤ ε*(-(Z t (k+2)))) :
    (2*Real.sqrt μ-μ*ε^2)*(∫ t in a..b, -(Z t (k+2))) ≤
      2*Real.arctan ((-(Z a (k+1)))/(Real.sqrt μ*(-(Z a (k+2))))) +
        (∫ t in a..b, -(Z t k)) := by
  let U := clampPath hab Z
  have hc := continuous_clampPath hab (fun t ht => (hZ t ht).continuousWithinAt)
  have he : ∀ t ∈ Icc a b, U t = Z t := fun t ht => clampPath_of_mem hab Z ht
  have hCoord (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun u => -(U u (j+1))) (-(F μ (Z t) (j+1))) (Icc a b) t := by
    apply ((hasDerivWithinAt_coord (hZ t ht) (j+1)).neg).congr
      (fun u hu => by rw [he u hu]; rfl) (by rw [he t ht]; rfl)
  have h := depleted_pair_angle_sharp_scalar (x := fun t => -(U t (k+2)))
    (y := fun t => -(U t (k+1))) (z := fun t => -(U t k)) (w := fun t => -(U t (k+3))) hμ hab
    ((continuous_coord_comp hc (k+2)).neg) ((continuous_coord_comp hc (k+1)).neg)
    ((continuous_coord_comp hc k).neg)
    (fun t ht => by simpa only [he t ht] using hx t ht)
    (fun t ht => by simpa only [he t ht] using hy t ht)
    (fun t ht => by simpa only [he t ht] using hz t ht)
    (fun t ht => by simpa only [he t ht,abs_neg] using hw t ht)
    (fun t ht => by
      have hd := hCoord k t ht
      simp only [F_apply,prev_succ] at hd
      simp only [he t ht]
      convert hd using 1
      ring)
    (fun t ht => by
      have hd := hCoord (k+1) t ht
      simp only [F_apply,prev_succ] at hd
      simp only [he t ht]
      convert hd using 1
      ring)
  have hEq (j : ℕ) : (∫ t in a..b, -(U t j)) = ∫ t in a..b, -(Z t j) :=
    intervalIntegral.integral_congr (fun t ht => by rw [he t (by simpa [uIcc_of_le hab] using ht)])
  have hA : a ∈ Icc a b := left_mem_Icc.2 hab
  rw [hEq,hEq] at h
  simpa only [he a hA] using h

/-- Coarse form of the depleted-pair bound, with a universal π angular cost. -/
theorem depleted_pair_angle {μ a b ε : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (hx : ∀ t ∈ Icc a b, 0 < -(Z t (k+2)))
    (hy : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+1))) (hz : ∀ t ∈ Icc a b, 0 ≤ -(Z t k))
    (hw : ∀ t ∈ Icc a b, |Z t (k+3)| ≤ ε*(-(Z t (k+2)))) :
    (2*Real.sqrt μ-μ*ε^2)*(∫ t in a..b, -(Z t (k+2))) ≤ π + (∫ t in a..b, -(Z t k)) := by
  have h := depleted_pair_angle_sharp hμ hab hZ k hx hy hz hw
  have hA := Real.arctan_lt_pi_div_two ((-(Z a (k+1)))/(Real.sqrt μ*(-(Z a (k+2)))))
  linarith only [h,hA]

/-- Pure finite-depth iteration of the two-shell affine exposure recurrence.
The form has no division and includes zero multiplier. -/
theorem depleted_geometric_iteration {q : ℝ} (hQ : 0 ≤ q) (E : ℕ → ℝ) (d : ℕ)
    (hstep : ∀ j < d, q * E (j+1) ≤ π + E j) :
    q^d * E d ≤ E 0 + π * (∑ j ∈ Finset.range d, q^j) := by
  have hmain : ∀ n ≤ d, q^n * E n ≤ E 0 + π * (∑ j ∈ Finset.range n, q^j) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ihn =>
      intro hn
      have hmul := mul_le_mul_of_nonneg_left (hstep n (by omega)) (pow_nonneg hQ n)
      have hp := ihn (by omega)
      rw [pow_succ, Finset.sum_range_succ]
      nlinarith only [hmul,hp]
  exact hmain d le_rfl

/-- Repeated depletion over depth d on one common interval. -/
theorem depleted_pair_depth {μ a b ε : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    (hQ : 0 ≤ 2*Real.sqrt μ-μ*ε^2)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k d : ℕ)
    (hx : ∀ j < d, ∀ t ∈ Icc a b, 0 < -(Z t (k+2*j+2)))
    (hy : ∀ j < d, ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+2*j+1)))
    (hz : ∀ j < d, ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+2*j)))
    (hw : ∀ j < d, ∀ t ∈ Icc a b, |Z t (k+2*j+3)| ≤ ε*(-(Z t (k+2*j+2)))) :
    let q := 2*Real.sqrt μ-μ*ε^2
    q^d*(∫ t in a..b, -(Z t (k+2*d))) ≤
      (∫ t in a..b, -(Z t k)) + π*(∑ j ∈ Finset.range d, q^j) := by
  let E := fun j => ∫ t in a..b, -(Z t (k+2*j))
  have h := depleted_geometric_iteration hQ E d (fun j hj => by
    have hstep := depleted_pair_angle hμ hab hZ (k+2*j) (hx j hj) (hy j hj) (hz j hj) (hw j hj)
    simpa only [E,show k+2*(j+1)=k+2*j+2 by omega] using hstep)
  simpa [E] using h

/-- The variable-cost version retains the true angular costs of the pairs. -/
theorem depleted_weighted_iteration {q : ℝ} (hq : 0 ≤ q) (E C : ℕ → ℝ) (d : ℕ)
    (hstep : ∀ j < d, q * E (j+1) ≤ C j + E j) :
    q^d * E d ≤ E 0 + ∑ j ∈ Finset.range d, q^j * C j := by
  have hmain : ∀ n ≤ d, q^n * E n ≤ E 0 + ∑ j ∈ Finset.range n, q^j * C j := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ihn =>
      intro hn
      have hmul := mul_le_mul_of_nonneg_left (hstep n (by omega)) (pow_nonneg hq n)
      have hp := ihn (by omega)
      rw [pow_succ, Finset.sum_range_succ]
      nlinarith only [hmul,hp]
  exact hmain d le_rfl

/-- The finite-depth estimate with the initial angle retained in each term. -/
theorem depleted_pair_depth_sharp {μ a b ε : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    (hq : 0 ≤ 2*Real.sqrt μ-μ*ε^2)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k d : ℕ)
    (hx : ∀ j < d, ∀ t ∈ Icc a b, 0 < -(Z t (k+2*j+2)))
    (hy : ∀ j < d, ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+2*j+1)))
    (hz : ∀ j < d, ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+2*j)))
    (hw : ∀ j < d, ∀ t ∈ Icc a b, |Z t (k+2*j+3)| ≤ ε*(-(Z t (k+2*j+2)))) :
    let q := 2*Real.sqrt μ-μ*ε^2
    q^d*(∫ t in a..b, -(Z t (k+2*d))) ≤ (∫ t in a..b, -(Z t k)) +
      ∑ j ∈ Finset.range d, q^j * (2*Real.arctan
        ((-(Z a (k+2*j+1)))/(Real.sqrt μ*(-(Z a (k+2*j+2)))))) := by
  let E := fun j => ∫ t in a..b, -(Z t (k+2*j))
  let C := fun j => 2*Real.arctan ((-(Z a (k+2*j+1)))/(Real.sqrt μ*(-(Z a (k+2*j+2)))))
  have hh := depleted_weighted_iteration hq E C d (fun j hj => by
    have hstep := depleted_pair_angle_sharp hμ hab hZ (k+2*j) (hx j hj) (hy j hj) (hz j hj) (hw j hj)
    simpa only [E,C,show k+2*(j+1)=k+2*j+2 by omega] using hstep)
  simpa [E,C] using hh

/-- Occupation budget at the anchor and the angular recurrence at every
successive depleted pair give a duration cost for the positive excess of
top exposure over the summed finite-depth angular costs. -/
theorem depleted_pair_depth_time_fourth {μ T a b ε : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hq : 0 ≤ 2*Real.sqrt μ-μ*ε^2)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (k d : ℕ) (hbase : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3)))
    (hx : ∀ j < d, ∀ t ∈ Icc a b, 0 < -(Z t (k+3+2*j+2)))
    (hy : ∀ j < d, ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3+2*j+1)))
    (hz : ∀ j < d, ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+3+2*j)))
    (hw : ∀ j < d, ∀ t ∈ Icc a b, |Z t (k+3+2*j+3)| ≤ ε*(-(Z t (k+3+2*j+2)))) :
    let q := 2*Real.sqrt μ-μ*ε^2
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    let excess := max 0 (q^d*(∫ t in a..b, -(Z t (k+3+2*d))) -
      π*(∑ j ∈ Finset.range d, q^j))
    (excess*r^(k+3))^4 ≤ (b-a)^3*(M^3*(5+r)/r)*r^(k+3) := by
  intro q r M excess
  have hsub : Icc a b ⊆ Ico 0 T := fun t ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  have hcl (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t := (hZ t (hsub ht)).mono hsub
  have hangle := depleted_pair_depth hμ hab hq hcl (k+3) d hx hy hz hw
  have hexpEq : (∫ t in a..b, negPart (Z t) (k+3)) = ∫ t in a..b, -(Z t (k+3)) :=
    intervalIntegral.integral_congr (fun t ht => by
      have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
      simp only [negPart,max_eq_left (hbase t ht')])
  have hexp0 : 0 ≤ ∫ t in a..b, negPart (Z t) (k+3) :=
    intervalIntegral.integral_nonneg hab (fun t _ => le_max_right (-(Z t (k+3))) 0)
  have hex : excess ≤ ∫ t in a..b, negPart (Z t) (k+3) := by
    apply max_le hexp0
    rw [hexpEq]
    dsimp only [q] at *
    linarith only [hangle]
  have hwt : 0 ≤ r^(k+3) := by dsimp [r]; positivity
  have hh := pow_le_pow_left₀
    (mul_nonneg (le_max_left _ _) hwt) (mul_le_mul_of_nonneg_right hex hwt) 4
  exact hh.trans (physical_exposure_time_fourth hμ hμ1 hZ ha hab hb k)

end Obukhov
