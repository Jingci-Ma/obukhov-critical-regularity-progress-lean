import Obukhov.ExposureContinuation

set_option autoImplicit false

namespace Obukhov

noncomputable def periodTwoEnergy (μ x y : ℝ) : ℝ :=
  (x^2 + μ*y^2) / (1-μ^2)

/-- The two weighted half-tail energies have exact signed boundary fluxes. -/
theorem periodTwo_energy_hasDerivWithinAt {μ t : ℝ} {s : Set ℝ} {x y : ℝ → ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1)
    (hx : HasDerivWithinAt x (μ*y t^2 - x t*y t) s t)
    (hy : HasDerivWithinAt y (μ*x t^2 - x t*y t) s t) :
    HasDerivWithinAt (fun u => periodTwoEnergy μ (x u) (y u))
      (-2*y t*x t^2) s t ∧
    HasDerivWithinAt (fun u => periodTwoEnergy μ (y u) (x u))
      (-2*x t*y t^2) s t := by
  have hne : 1 - μ^2 ≠ 0 := by
    have hsq : μ ^ 2 < 1 := by nlinarith [mul_pos hμ (sub_pos.2 hμ1)]
    exact (sub_pos.mpr hsq).ne'
  constructor
  · unfold periodTwoEnergy
    convert ((hx.pow 2).add ((hy.pow 2).const_mul μ)).div_const (1-μ^2) using 1
    field_simp
    ring
  · unfold periodTwoEnergy
    convert ((hy.pow 2).add ((hx.pow 2).const_mul μ)).div_const (1-μ^2) using 1
    field_simp
    ring

theorem periodTwo_ordinary_energy_hasDerivWithinAt {μ t : ℝ} {s : Set ℝ} {x y : ℝ → ℝ}
    (hx : HasDerivWithinAt x (μ*y t^2 - x t*y t) s t)
    (hy : HasDerivWithinAt y (μ*x t^2 - x t*y t) s t) :
    HasDerivWithinAt (fun u => x u^2 + y u^2)
      (2*(μ-1)*x t*y t*(x t+y t)) s t := by
  convert (hx.pow 2).add (hy.pow 2) using 1
  ring

theorem periodTwo_energy_zero_second (μ x : ℝ) :
    periodTwoEnergy μ 0 x = μ * periodTwoEnergy μ x 0 := by
  simp [periodTwoEnergy, mul_div_assoc]

theorem periodTwo_quadrant_energy_nonpos {μ x y : ℝ} (hμ1 : μ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*(μ-1)*x*y*(x+y) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hμ1)) hx) hy)
    (add_nonneg hx hy)

theorem periodTwo_sum_hasDerivWithinAt {μ t : ℝ} {s : Set ℝ} {x y : ℝ → ℝ}
    (hx : HasDerivWithinAt x (μ*y t^2 - x t*y t) s t)
    (hy : HasDerivWithinAt y (μ*x t^2 - x t*y t) s t) :
    HasDerivWithinAt (fun u => x u + y u)
      ((μ-1)/2*(x t+y t)^2 + (μ+1)/2*(x t-y t)^2) s t := by
  convert hx.add hy using 1
  ring

theorem periodTwo_difference_hasDerivWithinAt {μ t : ℝ} {s : Set ℝ} {x y : ℝ → ℝ}
    (hx : HasDerivWithinAt x (μ*y t^2 - x t*y t) s t)
    (hy : HasDerivWithinAt y (μ*x t^2 - x t*y t) s t) :
    HasDerivWithinAt (fun u => x u - y u) (-μ*(x t+y t)*(x t-y t)) s t := by
  convert hx.sub hy using 1
  ring

theorem periodTwo_ratio_hasDerivWithinAt {μ t : ℝ} {s : Set ℝ} {x y : ℝ → ℝ}
    (hne : x t + y t ≠ 0)
    (hx : HasDerivWithinAt x (μ*y t^2 - x t*y t) s t)
    (hy : HasDerivWithinAt y (μ*x t^2 - x t*y t) s t) :
    HasDerivWithinAt (fun u => (x u-y u)/(x u+y u))
      (-(x t+y t)/2 * ((x t-y t)/(x t+y t)) *
        ((3*μ-1)+(μ+1)*((x t-y t)/(x t+y t))^2)) s t := by
  convert (periodTwo_difference_hasDerivWithinAt hx hy).div
    (periodTwo_sum_hasDerivWithinAt hx hy) hne using 1
  field_simp
  ring

theorem periodTwo_ratio_bracket_pos {μ ρ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    (hρ : 1-μ ≤ ρ) : 0 < (3*μ-1)+(μ+1)*ρ^2 := by
  have h0 : 0 ≤ 1-μ := by linarith
  have hs : (1-μ)^2 ≤ ρ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (show 0 ≤ ρ+1-μ by linarith)]
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ μ+1 by linarith)
  have hp : 0 < μ*(1+(1-μ)+μ^2) := by positivity
  nlinarith


open Set

/-- On a positive-sum interval, the sum decays no faster than the scalar
Riccati solution. This is the algebraic source of the logarithmic dose. -/
theorem periodTwo_sum_reciprocal_bound {μ a b : ℝ} (hμ : -1 ≤ μ) (hab : a ≤ b)
    {x y : ℝ → ℝ}
    (hpos : ∀ t ∈ Icc a b, 0 < x t + y t)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (μ*y t^2-x t*y t) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (μ*x t^2-x t*y t) (Icc a b) t) :
    (x b + y b)⁻¹ ≤ (x a + y a)⁻¹ + (1-μ)/2*(b-a) := by
  let g (t : ℝ) := (x t + y t)⁻¹ - (1-μ)/2*t
  let v (t : ℝ) := -(((μ-1)/2*(x t+y t)^2 + (μ+1)/2*(x t-y t)^2) /
      (x t+y t)^2) - (1-μ)/2
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt g (v t) (Icc a b) t := by
    have hz := (periodTwo_sum_hasDerivWithinAt (hx t ht) (hy t ht)).inv (hpos t ht).ne'
    convert hz.sub ((hasDerivWithinAt_id t (Icc a b)).const_mul ((1-μ)/2)) using 1
    simp only [v, mul_one, neg_div]
  have hm : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hd t ht).continuousWithinAt)
    · intro t ht
      exact (hd t (interior_subset ht)).mono interior_subset
    · intro t ht
      have hp : 0 < (x t+y t)^2 := sq_pos_of_pos (hpos t (interior_subset ht))
      change -(_ / _) - _ ≤ 0
      have h₁ : 0 ≤ (μ+1)/2*(x t-y t)^2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h₂ : (μ-1)/2 ≤ (((μ-1)/2*(x t+y t)^2 + (μ+1)/2*(x t-y t)^2) /
          (x t+y t)^2) := (le_div_iff₀ hp).2 (by linarith)
      linarith
  have hf := hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  dsimp [g] at hf
  linarith

end Obukhov
