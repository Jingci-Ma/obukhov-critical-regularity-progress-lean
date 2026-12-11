import Obukhov.TerminalLogBounds

/-! A scalar asymptotic cap for quadratic-exposure logarithmic growth. -/

open Filter
open scoped Topology

noncomputable section

namespace Obukhov

/-- The leading coefficient of an eventual affine/log product dominating
the indicated (n log n) lower bound must be at least one half.
All lower-order constants are arbitrary. -/
theorem half_le_of_eventual_log_product {S A κ c B B' D : ℝ}
    (hS : 0 < S) (hA : 0 < A) (hκ : 0 < κ) (hc : 0 ≤ c)
    (h : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)/2 * Real.log ((n:ℝ)/S) - D*n ≤
        (c*Real.log ((n:ℝ)+κ)+B)*(A*n+B')) :
    (1/2 : ℝ) ≤ c*A := by
  let l := fun n : ℕ => Real.log (n : ℝ)
  let F := fun n : ℕ => (1/2 : ℝ) - (Real.log S/2+D)/l n
  let G := fun n : ℕ => (c+(c*Real.log (1+κ)+B)/l n)*(A+B'/(n:ℝ))
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hln : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hli : Tendsto (fun n => (l n)⁻¹) atTop (𝓝 0) := hln.inv_tendsto_atTop
  have hni : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) := hnat.inv_tendsto_atTop
  have hF : Tendsto F atTop (𝓝 (1/2 : ℝ)) := by
    dsimp [F]
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1/2:ℝ))).sub (hli.const_mul (Real.log S/2+D))
  have hG : Tendsto G atTop (𝓝 (c*A)) := by
    dsimp [G]
    simpa [div_eq_mul_inv] using
      ((tendsto_const_nhds (x := c)).add (hli.const_mul (c*Real.log (1+κ)+B))).mul
        ((tendsto_const_nhds (x := A)).add (hni.const_mul B'))
  apply le_of_tendsto_of_tendsto hF hG
  filter_upwards [h, hnat.eventually (eventually_gt_atTop (1:ℝ)),
    hnat.eventually (eventually_ge_atTop (-B'/A))] with n hn hn1 hnB
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl0 : 0 < l n := Real.log_pos hn1
  have hsign : 0 ≤ A*(n:ℝ)+B' := by
    have hb := (div_le_iff₀ hA).mp hnB
    linarith
  have hlog : Real.log ((n:ℝ)+κ) ≤ l n + Real.log (1+κ) := by
    calc
      _ ≤ Real.log ((n:ℝ)*(1+κ)) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.mpr hn1.le) hκ.le]
      _ = _ := by rw [Real.log_mul hn0.ne' (by positivity : (1+κ:ℝ) ≠ 0)]
  refine le_of_mul_le_mul_left ?_ (mul_pos hn0 hl0)
  calc
    (n:ℝ)*l n*F n = (n:ℝ)/2 * Real.log ((n:ℝ)/S) - D*n := by
      rw [Real.log_div hn0.ne' hS.ne']
      change (n:ℝ)*l n*((1/2:ℝ) - (Real.log S/2+D)/l n) =
        (n:ℝ)/2*(l n-Real.log S)-D*n
      field_simp [hl0.ne']
      ring
    _ ≤ _ := hn
    _ ≤ (c*(l n + Real.log (1+κ))+B)*(A*n+B') :=
      mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hlog hc) B) hsign
    _ = (n:ℝ)*l n*G n := by
      dsimp [G]
      field_simp [hn0.ne',hl0.ne']
      ring

end Obukhov
