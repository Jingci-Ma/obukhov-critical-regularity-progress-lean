import Obukhov.ExposureContinuation

namespace Obukhov

/-- The nonnegative part lost by replacing the oriented upstream product
with its absolute-value estimate. -/
theorem upstream_orientation_residual_nonneg (a v ε : ℝ) (hε : 0 < ε) :
    0 ≤ |a| - a * v / (|v| + ε) := by
  have h : 0 < |v| + ε := by positivity
  apply sub_nonneg.mpr
  apply (div_le_iff₀ h).2
  calc
    a * v ≤ |a * v| := le_abs_self _
    _ = |a| * |v| := abs_mul _ _
    _ ≤ |a| * (|v| + ε) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (abs_nonneg _)

/-- Opposing signs contribute the whole older amplitude to the residual. -/
theorem upstream_orientation_residual_of_mul_nonpos (a v ε : ℝ)
    (hε : 0 < ε) (hav : a * v ≤ 0) :
    |a| ≤ |a| - a * v / (|v| + ε) := by
  have h : 0 < |v| + ε := by positivity
  linarith [div_nonpos_of_nonpos_of_nonneg hav h.le]

/-- Exact completion of squares for the regularized upstream differential identity. -/
theorem upstream_young_residual (r w a v y d ε : ℝ)
    (hw : 0 < w) (hε : 0 < ε) (hd : d = r ^ 2 * y ^ 2 - a * v) :
    2 * r * |y| +
      (Real.sqrt (w * (|v| + ε)) - r * |y| / Real.sqrt (w * (|v| + ε))) ^ 2 +
      (|a| - a * v / (|v| + ε)) / w =
    w * |v| + |a| / w + w * ε + (d / (|v| + ε)) / w := by
  have hv : 0 < |v| + ε := by positivity
  have hW : 0 < w * (|v| + ε) := mul_pos hw hv
  let s := Real.sqrt (w * (|v| + ε))
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hW).ne'
  have hs2 : s ^ 2 = w * (|v| + ε) := Real.sq_sqrt hW.le
  have hcross : s * (r * |y| / s) = r * |y| := by field_simp
  have hratio : (r * |y| / s) ^ 2 = (r ^ 2 * y ^ 2 / (|v| + ε)) / w := by
    rw [div_pow, mul_pow, sq_abs, hs2]
    field_simp
  change 2 * r * |y| + (s - r * |y| / s) ^ 2 +
    (|a| - a * v / (|v| + ε)) / w = _
  rw [sub_sq, mul_assoc 2 s, hcross, hs2, hratio, hd, sub_div, sub_div, sub_div]
  ring

open scoped BigOperators

/-- The two upstream terms cancel the main term except at the boundaries. -/
theorem upstream_young_weighted_telescope (q r w : ℝ) (U R : ℕ → ℝ)
    (hw : w ≠ 0) (hbalance : w * q + q ^ 2 / w = 2 * r)
    (hR : ∀ k, R k = w * U (k+1) + U k / w - 2 * r * U (k+2)) (n : ℕ) :
    (∑ k ∈ Finset.range n, q ^ k * R k) =
    (U 0 / w + (w + q / w) * U 1) -
      q ^ n * (U n / w + (w + q / w) * U (n+1)) := by
  let B (k : ℕ) := q ^ k * (U k / w + (w + q / w) * U (k+1))
  have hB (k : ℕ) : q ^ k * R k = B k - B (k+1) := by
    rw [hR, ← hbalance]
    dsimp [B]
    rw [pow_succ]
    field_simp
    ring
  have hsum : (∑ k ∈ Finset.range n, q ^ k * R k) = B 0 - B n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, hB]
        ring
  simpa [B] using hsum

theorem upstream_young_geometric_balance (q r : ℝ) (hq : 0 < q)
    (hr : 0 ≤ r) (hcube : q ^ 3 = r ^ 2) :
    Real.sqrt q * q + q ^ 2 / Real.sqrt q = 2 * r := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq.le
  have hprod : (Real.sqrt q * q) ^ 2 = r ^ 2 := by
    rw [mul_pow, hsq, ← hcube]
    ring
  have hp : 0 ≤ Real.sqrt q * q := mul_nonneg hs.le hq.le
  have he : Real.sqrt q * q = r := by
    nlinarith [sq_nonneg (Real.sqrt q * q - r)]
  have hdiv : q ^ 2 / Real.sqrt q = Real.sqrt q * q := by
    apply (div_eq_iff hs.ne').2
    nlinarith
  rw [hdiv, he]
  ring


open Set MeasureTheory

noncomputable def upstreamYoungPrimitive (ε v : ℝ) :=
  ∫ x in (0 : ℝ)..v, (1 : ℝ) / (|x| + ε)

theorem upstreamYoungPrimitive_hasDerivAt {ε v : ℝ} (hε : 0 < ε) :
    HasDerivAt (upstreamYoungPrimitive ε) (1 / (|v| + ε)) v := by
  have hh : Continuous (fun x : ℝ => (1 : ℝ) / (|x| + ε)) :=
    continuous_const.div (continuous_abs.add continuous_const) (fun x => by positivity)
  exact intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
    hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt

noncomputable def upstreamYoungBoundary (q w : ℝ) (n : ℕ) (U : ℕ → ℝ) : ℝ :=
  q ^ n * (|U n| / w + (w + q / w) * |U (n+1)|)

noncomputable def upstreamYoungResidual (q r w ε : ℝ) (n : ℕ) (U : ℕ → ℝ) :=
  ∑ k ∈ Finset.range n, q ^ k *
    ((Real.sqrt (w * (|U (k+1)| + ε)) -
      r * |U (k+2)| / Real.sqrt (w * (|U (k+1)| + ε))) ^ 2 +
    (|U k| - U k * U (k+1) / (|U (k+1)| + ε)) / w - w * ε)

noncomputable def upstreamYoungPotential (q w ε : ℝ) (n : ℕ) (U : ℕ → ℝ) :=
  ∑ k ∈ Finset.range n, q ^ k / w * upstreamYoungPrimitive ε (U (k+1))

theorem upstream_young_potential_hasDerivWithinAt
    {q r w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (hbalance : w * q + q ^ 2 / w = 2 * r)
    (n : ℕ) {U : ℝ → ℕ → ℝ} {s : Set ℝ} {t : ℝ}
    (hU : ∀ k, HasDerivWithinAt (fun x => U x (k+1))
      (r^2 * U t (k+2)^2 - U t k * U t (k+1)) s t) :
    HasDerivWithinAt (fun x => upstreamYoungPotential q w ε n (U x))
      (upstreamYoungResidual q r w ε n (U t) - upstreamYoungBoundary q w 0 (U t) +
        upstreamYoungBoundary q w n (U t)) s t := by
  let R (k : ℕ) := w * |U t (k+1)| + |U t k| / w - 2 * r * |U t (k+2)|
  have htel := upstream_young_weighted_telescope q r w (fun k => |U t k|) R
    hw.ne' hbalance (fun _ => rfl) n
  have H (k : ℕ) := upstream_young_residual r w (U t k) (U t (k+1)) (U t (k+2))
    (r^2 * U t (k+2)^2 - U t k * U t (k+1)) ε hw hε rfl
  have hpoint (k : ℕ) :
      q ^ k / w * ((1 / (|U t (k+1)| + ε)) *
      (r ^ 2 * U t (k+2) ^ 2 - U t k * U t (k+1))) =
      q ^ k *
        ((Real.sqrt (w * (|U t (k+1)| + ε)) -
          r * |U t (k+2)| / Real.sqrt (w * (|U t (k+1)| + ε))) ^ 2 +
        (|U t k| - U t k * U t (k+1) / (|U t (k+1)| + ε)) / w - w * ε)
       - q ^ k * R k := by
    dsimp [R]
    linear_combination -q ^ k * H k
  have hdiff := HasDerivWithinAt.fun_sum (u := Finset.range n)
    (fun k _ => ((upstreamYoungPrimitive_hasDerivAt (v := U t (k+1)) hε).comp_hasDerivWithinAt t (hU k)).const_mul (q ^ k / w))
  convert hdiff using 1
  simp_rw [hpoint, Finset.sum_sub_distrib, htel]
  simp only [upstreamYoungResidual, upstreamYoungBoundary, pow_zero, one_mul]
  ring


/-- Exact integrated entropy with both finite-range boundaries, on a proper
compact time interval. The primitive is valid through every zero crossing. -/
theorem upstream_young_proper_window
    {q r w ε a b : ℝ} (hw : 0 < w) (hε : 0 < ε) (hbalance : w * q + q ^ 2 / w = 2 * r)
    (hab : a ≤ b) (n : ℕ) {U : ℝ → ℕ → ℝ}
    (hcont : ∀ k, ContinuousOn (fun x => U x k) (Icc a b))
    (hU : ∀ x ∈ Ioo a b, ∀ k, HasDerivWithinAt (fun u => U u (k+1))
      (r^2 * U x (k+2)^2 - U x k * U x (k+1)) (Icc a b) x) :
    (∫ x in a..b, upstreamYoungResidual q r w ε n (U x) -
      upstreamYoungBoundary q w 0 (U x) + upstreamYoungBoundary q w n (U x)) =
      upstreamYoungPotential q w ε n (U b) - upstreamYoungPotential q w ε n (U a) := by
  have hp : Continuous (upstreamYoungPrimitive ε) :=
    continuous_iff_continuousAt.mpr fun v =>
      (upstreamYoungPrimitive_hasDerivAt (v := v) hε).continuousAt
  have hb (m : ℕ) : ContinuousOn (fun x => upstreamYoungBoundary q w m (U x)) (Icc a b) := by
    unfold upstreamYoungBoundary
    fun_prop
  have hR : ContinuousOn (fun x => upstreamYoungResidual q r w ε n (U x)) (Icc a b) := by
    unfold upstreamYoungResidual
    apply continuousOn_finset_sum _ (fun k _ => ?_)
    have hden (x : ℝ) (_ : x ∈ Icc a b) : |U x (k+1)| + ε ≠ 0 := by positivity
    have hs (x : ℝ) (_ : x ∈ Icc a b) :
        Real.sqrt (w * (|U x (k+1)| + ε)) ≠ 0 := by positivity
    have h1 : ContinuousOn (fun x => r * |U x (k+2)| /
        Real.sqrt (w * (|U x (k+1)| + ε))) (Icc a b) := by
      apply ContinuousOn.div _ _ hs <;> fun_prop
    have h2 : ContinuousOn (fun x => U x k * U x (k+1) / (|U x (k+1)| + ε))
        (Icc a b) := by
      apply ContinuousOn.div _ _ hden <;> fun_prop
    exact continuousOn_const.mul (((((continuousOn_const.mul
      ((hcont (k+1)).abs.add continuousOn_const)).sqrt.sub h1).pow 2).add
      ((((hcont k).abs.sub h2).div_const w))).sub continuousOn_const)
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
  · unfold upstreamYoungPotential
    apply continuousOn_finset_sum _ (fun k _ => ?_)
    exact continuousOn_const.mul (hp.comp_continuousOn (hcont (k+1)))
  · intro x hx
    have hd := upstream_young_potential_hasDerivWithinAt hw hε hbalance n (hU x hx)
    exact (hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · exact (by simpa [uIcc_of_le hab] using (hR.sub (hb 0)).add (hb n) :
      ContinuousOn (fun x => upstreamYoungResidual q r w ε n (U x) -
        upstreamYoungBoundary q w 0 (U x) + upstreamYoungBoundary q w n (U x)) (uIcc a b)).intervalIntegrable


theorem upstream_young_preterminal_window
    {μ q T a b : ℝ} (hμ : 0 < μ) (hq : 0 < q) (hqμ : q ^ 3 = μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x in a..b, upstreamYoungResidual q (Real.sqrt μ) (Real.sqrt q) ε n (Z x) -
      upstreamYoungBoundary q (Real.sqrt q) 0 (Z x) +
        upstreamYoungBoundary q (Real.sqrt q) n (Z x)) =
      upstreamYoungPotential q (Real.sqrt q) ε n (Z b) -
        upstreamYoungPotential q (Real.sqrt q) ε n (Z a) := by
  have hsq : (Real.sqrt μ)^2 = μ := Real.sq_sqrt hμ.le
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt Z (F μ (Z x)) (Icc a b) x :=
    (hZ x ⟨ha.trans hx.1, hx.2.trans_lt hb⟩).mono fun _ hy =>
      ⟨ha.trans hy.1, hy.2.trans_lt hb⟩
  apply upstream_young_proper_window (Real.sqrt_pos.2 hq) hε
    (upstream_young_geometric_balance q _ hq (Real.sqrt_nonneg _) (hqμ.trans hsq.symm))
      hab n
  · intro k x hx
    exact (hasDerivWithinAt_coord (hd x hx) k).continuousWithinAt
  · intro x hx k
    simpa only [F_apply, prev_succ, hsq] using
      hasDerivWithinAt_coord (hd x (Ioo_subset_Icc_self hx)) (k+1)

end Obukhov
