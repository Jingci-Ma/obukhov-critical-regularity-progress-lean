import Obukhov.UpstreamLogToll
import Mathlib.Analysis.Normed.Group.Tannery

open Set Filter
open scoped Topology
noncomputable section
namespace Obukhov

/-- A geometric amplitude cap becomes only a linear coordinate cap
after the signed logarithmic primitive. -/
theorem upstreamLogPrimitive_geometric_bound {ε r D x : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1) (j : ℕ) (hD : 0 ≤ D)
    (hx : |x| ≤ D/r^j) :
    |upstreamLogPrimitive ε x| ≤ Real.log (1+D/ε) + (j:ℝ)*(-Real.log r) := by
  rw [abs_upstreamLogPrimitive hε]
  have hpow : 0 < r^j := pow_pos hr _
  have hpow1 : r^j ≤ 1 := pow_le_one₀ hr.le hr1
  have hL : 0 < 1 + |x|/ε := by positivity
  have hE : 0 < 1 + D/ε := by positivity
  have h1 : 1 + |x|/ε ≤ (1+D/ε)/r^j := by
    apply (le_div_iff₀ hpow).2
    have he := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hε.le) hpow.le
    have hs : D/r^j/ε*r^j = D/ε := by field_simp
    rw [hs] at he
    rw [add_mul,one_mul]
    exact add_le_add hpow1 he
  calc
    _ ≤ Real.log ((1+D/ε)/r^j) := Real.log_le_log hL h1
    _ = _ := by rw [Real.log_div hE.ne' hpow.ne',Real.log_pow]; ring

/-- A geometric coordinate cap guarantees summability of the weighted
log arms even if the unweighted coordinate vector is not square summable. -/
theorem upstream_log_summable_of_geometric_bound {r q ε D : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) (hD : 0 ≤ D)
    {V : ℕ → ℝ} (hV : ∀ j, |V j| ≤ D/r^j) :
    Summable (fun j : ℕ => q^j*upstreamLogPrimitive ε (V (j+1))) := by
  let A := Real.log (1+D/ε)
  let B := -Real.log r
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq0]
  have hlinear : Summable (fun j : ℕ => (j:ℝ)*q^j) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq)
  have hsum : Summable (fun j : ℕ => q^j*(A+(j+1:ℕ)*B)) := by
    have hsum0 := (summable_geometric_of_norm_lt_one hq).mul_left (A+B)
    have hsum1 := hlinear.mul_left B
    convert hsum0.add hsum1 using 1
    funext j
    push_cast
    ring
  refine hsum.of_norm_bounded (fun j => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq0 _)]
  exact mul_le_mul_of_nonneg_left
    (upstreamLogPrimitive_geometric_bound hε hr hr1 (j+1) hD (hV (j+1))) (pow_nonneg hq0 _)

/-- Proper coordinates and every continuous terminal extension obey the
same geometric bound, with the initial physical norm unchanged. -/
theorem closed_coordinate_geometric_bound {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {U : ℝ → ℕ → ℝ} (hU : ∀ j, Continuous (fun t => U t j))
    (hEq : ∀ t ∈ Ico 0 T, ∀ j, U t j = Z t j) {t : ℝ} (ht : t ∈ Icc 0 T) (j : ℕ) :
    |U t j| ≤ ‖terminalPhysicalScale μ hμ1 (Z 0)‖/(Real.sqrt μ)^j := by
  let r := Real.sqrt μ
  let D := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hlt (s : ℝ) (hs : s ∈ Ico 0 T) : |U s j| ≤ D/r^j := by
    have hn := abs_apply_le (terminalPhysicalScale μ hμ1 (Z s)) j
    rw [terminalPhysicalScale_apply,abs_mul,abs_of_nonneg (pow_nonneg hr.le _),
      terminalPhysicalScale_norm_conserved hμ.le hμ1 hZ hs] at hn
    rw [hEq s hs j]
    exact (le_div_iff₀ (pow_pos hr _)).2 (by rwa [mul_comm])
  rcases ht.2.lt_or_eq with hh | heq
  · exact hlt t ⟨ht.1,hh⟩
  · subst t
    haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
    exact le_of_tendsto ((hU j).abs.continuousAt.continuousWithinAt)
      ((eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)).mono hlt)

/-- The geometric log functional has its expected coordinatewise
terminal limit, for any decaying summation weight q. -/
theorem upstream_log_functional_tendsto {μ T q ε : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {V : ℕ → ℝ}
    (hV : ∀ j, Tendsto (fun t => Z t j) (𝓝[Ico 0 T] T) (𝓝 (V j))) :
    Tendsto (fun t => ∑' j : ℕ, q^j*upstreamLogPrimitive ε (Z t (j+1)))
      (𝓝[Ico 0 T] T) (𝓝 (∑' j : ℕ, q^j*upstreamLogPrimitive ε (V (j+1)))) := by
  let r := Real.sqrt μ
  let D := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
  let A := Real.log (1+D/ε)
  let B := -Real.log r
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r ≤ 1 := by dsimp [r]; simpa using Real.sqrt_le_sqrt hμ1
  have hD : 0 ≤ D := norm_nonneg _
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq0]
  have hlinear : Summable (fun j : ℕ => (j:ℝ)*q^j) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq)
  have hsum : Summable (fun j : ℕ => q^j*(A+(j+1:ℕ)*B)) := by
    have hsum0 := (summable_geometric_of_norm_lt_one hq).mul_left (A+B)
    have hsum1 := hlinear.mul_left B
    convert hsum0.add hsum1 using 1
    funext j
    push_cast
    ring
  refine tendsto_tsum_of_dominated_convergence hsum (fun j => ?_) ?_
  · exact (((upstreamLogPrimitive_hasDerivAt hε (V (j+1))).continuousAt).tendsto.comp
      (hV (j+1))).const_mul (q^j)
  · filter_upwards [eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)] with t ht
    intro j
    have hn := abs_apply_le (terminalPhysicalScale μ hμ1 (Z t)) (j+1)
    rw [terminalPhysicalScale_apply,abs_mul,abs_of_nonneg (pow_nonneg hr.le _),
      terminalPhysicalScale_norm_conserved hμ.le hμ1 hZ ht] at hn
    have hx : |Z t (j+1)| ≤ D/r^(j+1) := (le_div_iff₀ (pow_pos hr _)).2 (by rwa [mul_comm])
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq0 _)]
    exact mul_le_mul_of_nonneg_left (upstreamLogPrimitive_geometric_bound hε hr hr1 (j+1)
      hD hx) (pow_nonneg hq0 _)

end Obukhov
