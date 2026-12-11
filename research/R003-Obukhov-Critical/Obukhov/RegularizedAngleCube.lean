import Obukhov.RegularizedAngle

open Set MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

private theorem cube_of_regularized_budget {J u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hC : ∀ h > (0:ℝ), J ≤ u*h+v/h^2) :
    (max J 0)^3 ≤ 8*u^2*v := by
  by_cases hJ : J ≤ 0
  · rw [max_eq_right hJ]
    simp only [zero_pow (by decide : (3:ℕ) ≠ 0)]
    positivity
  · have hJ0 := lt_of_not_ge hJ
    rw [max_eq_left hJ0.le]
    rcases eq_or_lt_of_le hu with hu0 | hu0
    · have hv' : 0 ≤ 2*v/J := by positivity
      let h := Real.sqrt (2*v/J+1)
      have hh : 0 < h := Real.sqrt_pos.mpr (by linarith)
      have hd : 0 < h^2 := sq_pos_of_pos hh
      have h := hC h hh
      rw [←hu0, zero_mul, zero_add] at h
      have h' := (le_div_iff₀ hd).1 h
      have he : (Real.sqrt (2*v/J+1))^2 = 2*v/J+1 := Real.sq_sqrt (by linarith)
      change J*(Real.sqrt (2*v/J+1))^2 ≤ v at h'
      rw [he] at h'
      have hn : J*(2*v/J+1) = 2*v+J := by field_simp [hJ0.ne']
      linarith only [h', hn, hJ0, hv]
    · let h := J/(2*u)
      have hh : 0 < h := div_pos hJ0 (by positivity)
      have he : u*h = J/2 := by dsimp [h]; field_simp [hu0.ne']
      have hc := hC h hh
      rw [he] at hc
      have hf := (le_div_iff₀ (sq_pos_of_pos hh)).1
        (show J/2 ≤ v/h^2 by linarith only [hc])
      have eqn : (J/2*h^2)*(8*u^2) = J^3 := by
        dsimp [h]
        field_simp [hu0.ne']
        ring
      exact eqn.symm.trans_le ((mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (by ring))

/-- The excess above the older-shell angle budget costs time and actual
outward physical flux. No assumption on successor amplitude, or its
number of transitions between comparable and depleted, is needed. -/
theorem active_window_regularized_angle_cube {μ d a b T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hd0 : 0 < d) (hd1 : d < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ)
    (hn : ∀ t ∈ Icc a b, Z t (k+2) ≤ 0) :
    let r := Real.sqrt μ
    let B := fun t => μ^(k+3)*frozenTailEnergy μ (k+3) (Z t)
    let J := r*(∫ t in a..b, -(Z t (k+2))) - (Real.pi - (d/(1-d)*Real.log d)/2) -
      (∫ t in a..b, |Z t k|)/2 - (d/2)*(∫ t in a..b, negPart (Z t) (k+1))
    d*(r^(k+2))^2*(max J 0)^3 ≤ 2*r^2*(b-a)^2*(B b-B a) := by
  intro r B J
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hR : 0 < r^(k+2) := pow_pos hr _
  have hB : 0 ≤ B b-B a := by
    rw [show B b-B a = ∫ t in a..b, 2*(-Z t (k+2))*(r^(k+3)*Z t (k+3))^2 from
      physical_suffix_flux_identity hμ.le hμ1 hZ ha hab hb (k+2)]
    exact intervalIntegral.integral_nonneg hab (fun t ht =>
      mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr (hn t ht))) (sq_nonneg _))
  let u := r*(b-a)
  let v := (B b-B a)/(4*d*(r^(k+2))^2)
  have hu : 0 ≤ u := mul_nonneg hr.le (sub_nonneg.mpr hab)
  have hD : 0 < d*(r^(k+2))^2 := mul_pos hd0 (sq_pos_of_pos hR)
  have hden : 0 < 4*d*(r^(k+2))^2 := by positivity
  have hv : 0 ≤ v := div_nonneg hB hden.le
  have hC (h : ℝ) (hh : 0 < h) : J ≤ u*h+v/h^2 := by
    have hc := active_window_regularized_angle_budget hμ hμ1 hd0 hd1 hh hZ ha hab hb k hn
    change r*(∫ t in a..b, -(Z t (k+2))) ≤
      Real.pi - (d/(1-d)*Real.log d)/2 + (r*h)*(b-a) +
        (∫ t in a..b, |Z t k|)/2 + (d/2)*(∫ t in a..b, negPart (Z t) (k+1)) +
        (B b-B a)/(4*d*h^2*(r^(k+2))^2) at hc
    have hfact : (B b-B a)/(4*d*h^2*(r^(k+2))^2) = v/h^2 := by
      dsimp [v]
      rw [div_div]
      congr 1
      ring
    rw [hfact] at hc
    dsimp [J,u]
    nlinarith only [hc]
  have hc := mul_le_mul_of_nonneg_left (cube_of_regularized_budget hu hv hC) hD.le
  refine hc.trans_eq ?_
  dsimp [u,v]
  field_simp [hd0.ne', hR.ne']
  ring

end Obukhov
