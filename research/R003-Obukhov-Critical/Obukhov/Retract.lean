import Obukhov.Basic

/-!
# A continuous radial cut-off

`cut R z = (R / max R ‖z‖) • z` is the radial retraction onto the closed ball of radius
`R > 0`. It is `2`-Lipschitz. Because `F` is homogeneous of degree two,
`F (cut R z) = c(z)^2 • F z` with `c(z) ∈ (0,1]`: the cut-off system is a time
reparametrisation of the true one, so every a priori estimate survives the cut-off.
-/

noncomputable section

namespace Obukhov

/-- The scalar factor of the radial retraction. -/
def cfac (R : ℝ) (z : L2) : ℝ := R / max R ‖z‖

def cut (R : ℝ) (z : L2) : L2 := cfac R z • z

lemma cfac_pos {R : ℝ} (hR : 0 < R) (z : L2) : 0 < cfac R z :=
  div_pos hR (lt_max_of_lt_left hR)

lemma cfac_le_one {R : ℝ} (hR : 0 < R) (z : L2) : cfac R z ≤ 1 :=
  (div_le_one (lt_max_of_lt_left hR)).2 (le_max_left _ _)

lemma cut_eq_self {R : ℝ} (hR : 0 < R) {z : L2} (hz : ‖z‖ ≤ R) : cut R z = z := by
  unfold cut cfac
  rw [max_eq_left hz, div_self hR.ne', one_smul]

lemma continuous_cfac {R : ℝ} (hR : 0 < R) : Continuous (cfac R) := by
  unfold cfac
  refine continuous_const.div (continuous_const.max continuous_norm) ?_
  intro z; exact (lt_max_of_lt_left hR).ne'

lemma norm_cut_le {R : ℝ} (hR : 0 < R) (z : L2) : ‖cut R z‖ ≤ R := by
  unfold cut cfac
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR (lt_max_of_lt_left hR))]
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_max_of_lt_left hR)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

/-- The radial retraction is `2`-Lipschitz. -/
lemma cut_lipschitz {R : ℝ} (hR : 0 < R) (x y : L2) :
    ‖cut R x - cut R y‖ ≤ 2 * ‖x - y‖ := by
  -- symmetric statement; reduce to `‖y‖ ≤ ‖x‖`
  wlog hxy : ‖y‖ ≤ ‖x‖ generalizing x y
  · have := this y x (le_of_not_ge hxy)
    rwa [norm_sub_rev, norm_sub_rev y x] at this
  have hd : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  by_cases hx : ‖x‖ ≤ R
  · rw [cut_eq_self hR hx, cut_eq_self hR (hxy.trans hx)]
    linarith [norm_nonneg (x - y)]
  push_neg at hx
  have hxpos : 0 < ‖x‖ := hR.trans hx
  have cx : cut R x = (R / ‖x‖) • x := by
    unfold cut cfac; rw [max_eq_right hx.le]
  by_cases hy : ‖y‖ ≤ R
  · rw [cx, cut_eq_self hR hy]
    have e : (R / ‖x‖) • x - y = ((R / ‖x‖) • x - x) + (x - y) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : ‖(R / ‖x‖) • x - x‖ = ‖x‖ - R := by
      rw [show (R / ‖x‖) • x - x = (R / ‖x‖ - 1) • x by rw [sub_smul, one_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos]
      · field_simp; ring
      · rw [sub_nonpos, div_le_one hxpos]; exact hx.le
    rw [this]; linarith
  push_neg at hy
  have hypos : 0 < ‖y‖ := hR.trans hy
  have cy : cut R y = (R / ‖y‖) • y := by
    unfold cut cfac; rw [max_eq_right hy.le]
  rw [cx, cy]
  have e : (R / ‖x‖) • x - (R / ‖y‖) • y = (R / ‖x‖) • (x - (‖x‖ / ‖y‖) • y) := by
    rw [smul_sub, smul_smul]
    congr 2
    field_simp
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hxpos)]
  have h2 : ‖x - (‖x‖ / ‖y‖) • y‖ ≤ ‖x - y‖ + (‖x‖ - ‖y‖) := by
    have e2 : x - (‖x‖ / ‖y‖) • y = (x - y) + (y - (‖x‖ / ‖y‖) • y) := by abel
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    have : ‖y - (‖x‖ / ‖y‖) • y‖ = ‖x‖ - ‖y‖ := by
      rw [show y - (‖x‖ / ‖y‖) • y = (1 - ‖x‖ / ‖y‖) • y by rw [sub_smul, one_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos]
      · field_simp; ring
      · rw [sub_nonpos, one_le_div hypos]; exact hxy
    rw [this]
  have hRx : R / ‖x‖ ≤ 1 := (div_le_one hxpos).2 hx.le
  have hRx0 : 0 ≤ R / ‖x‖ := (div_pos hR hxpos).le
  calc R / ‖x‖ * ‖x - (‖x‖ / ‖y‖) • y‖ ≤ 1 * (‖x - y‖ + (‖x‖ - ‖y‖)) :=
        mul_le_mul hRx h2 (norm_nonneg _) (by linarith [norm_nonneg (x - y)])
    _ ≤ 2 * ‖x - y‖ := by linarith

end Obukhov
