import Obukhov.WeightedMoment

/-! Endpoint signed-moment gradient budget. The geometric weight is q, with μ=q³. -/

open scoped InnerProductSpace BigOperators
open Set

noncomputable section
namespace Obukhov

private lemma momentV_sq_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : L2) :
    Summable fun k : ℕ => (momentV q z k)^2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (summable_sq z)
  have hh : (q ^ k)^2 ≤ 1 := pow_le_one₀ (pow_nonneg hq0 k) (pow_le_one₀ hq0 hq1)
  rw [momentV, mul_pow]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (z k))).trans_eq (one_mul _)

private lemma momentV_cross_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : L2) :
    Summable fun k : ℕ => momentV q z k * momentV q z (k+1) := by
  have h1 := momentV_sq_summable hq0 hq1 z
  have h2 := (summable_nat_add_iff 1).mpr h1
  refine Summable.of_norm_bounded ((h1.add h2).mul_right (1/2 : ℝ)) (fun k => ?_)
  change ‖momentV q z k * momentV q z (k+1)‖ ≤
    (momentV q z k ^ 2 + momentV q z (k+1)^2) * (1/2)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|momentV q z k| - |momentV q z (k+1)|),
    sq_abs (momentV q z k), sq_abs (momentV q z (k+1))]

private lemma momentRunLen_le (z : ℕ → ℝ) (k : ℕ) : runLen z k ≤ k := by
  induction k with
  | zero => simp [runLen]
  | succ k ih =>
    by_cases h : z k < 0
    · rw [runLen_neg h]; exact Nat.succ_le_succ ih
    · rw [runLen_of_nonneg (not_lt.mp h)]; exact Nat.zero_le _

private lemma moment_site_abs {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {t : ℝ} (ht : t ∈ Ico 0 T) (k : ℕ) :
    (Real.sqrt μ)^k * |Z t k| ≤ ‖Z 0‖ := by
  have hclosed : ∀ s ∈ Icc 0 t, HasDerivWithinAt Z (F μ (Z s)) (Icc 0 t) s :=
    fun s hs => (hZ s ⟨hs.1, hs.2.trans_lt ht.2⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩)
  have hsite := site_bound hμ.le hμ1 ht.1 hclosed t ⟨ht.1, le_rfl⟩ k
  have hw : μ ^ k ≤ μ ^ runLen (Z 0) k :=
    pow_le_pow_of_le_one hμ.le hμ1 (momentRunLen_le (Z 0) k)
  apply le_of_sq_le_sq' (norm_nonneg _)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hμ.le, sq_abs]
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans hsite

private lemma abs_signedMoment_le {q s M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hs : 0 < s) (hqs : q^2 < s) (z : L2)
    (hb : ∀ k, s^k * |z k| ≤ M) :
    |signedMoment q hq0 hq1 z| ≤ M * (∑' k : ℕ, (q^2 / s)^k) := by
  have hr0 : 0 ≤ q^2 / s := by positivity
  have hr1 : q^2 / s < 1 := (div_lt_one hs).2 hqs
  have hsum := (summable_geometric_of_lt_one hr0 hr1).mul_left M
  have hterm (k : ℕ) : ‖(q^2)^k * z k‖ ≤ M * (q^2 / s)^k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q^2)^k), div_pow]
    have hsk : 0 < s^k := pow_pos hs k
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hsk).2
    calc
      _ = (q^2)^k * (s^k * |z k|) := by ring
      _ ≤ (q^2)^k * M := mul_le_mul_of_nonneg_left (hb k) (by positivity)
      _ = _ := by ring
  have hsn := Summable.of_nonneg_of_le (fun k => norm_nonneg ((q^2)^k * z k)) hterm hsum
  rw [signedMoment_apply, abs_neg, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hsum)

/-- A pointwise budget equivalent to the squared gradient of the weighted shells
plus the squared zeroth shell. Its formula makes continuity immediate. -/
def endpointBudget (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (z : L2) : ℝ :=
  2 * (z 0)^2 - (2/q) * signedMoment q hq0.le hq1 (F (q^3) z)

theorem endpointBudget_continuous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Continuous (endpointBudget q hq0 hq1) := by
  have hq3 : q^3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
  exact (continuous_const.mul ((coord 0).continuous.pow 2)).sub
    (continuous_const.mul ((signedMoment q hq0.le hq1).continuous.comp
      (continuous_F (by positivity) hq3)))

private lemma endpoint_diff_sq_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (z : L2) :
    Summable fun k : ℕ => (momentV q z (k+1) - momentV q z k)^2 := by
  have hV := momentV_sq_summable hq0.le hq1.le z
  have hV' := (summable_nat_add_iff 1).2 hV
  exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => by
    nlinarith [sq_nonneg (momentV q z (k+1) + momentV q z k)])
    ((hV'.add hV).mul_left 2)

/-- At the threshold the signed moment dissipates a discrete squared gradient,
rather than the geometric square norm from the subendpoint estimate. -/
theorem endpointBudget_eq_gradient {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : L2) :
    endpointBudget q hq0 hq1 z =
      (z 0)^2 + ∑' k : ℕ, (momentV q z (k+1) - momentV q z k)^2 := by
  have hc := momentV_cross_summable hq0.le hq1.le z
  have hs := momentV_sq_summable hq0.le hq1.le z
  have hs' := (summable_nat_add_iff 1).2 hs
  have heq (k : ℕ) : (momentV q z (k+1)-momentV q z k)^2 =
      (momentV q z (k+1))^2 + (momentV q z k)^2 - 2*(momentV q z k*momentV q z (k+1)) :=
    by ring
  have hD : (∑' k : ℕ, (momentV q z (k+1)-momentV q z k)^2) =
      ((∑' k : ℕ, momentV q z k ^ 2) - (z 0)^2) +
        (∑' k : ℕ, momentV q z k ^ 2) - 2*(∑' k : ℕ, momentV q z k*momentV q z (k+1)) := by
    simp_rw [heq]
    rw [(hs'.add hs).tsum_sub (hc.mul_left 2), hs'.tsum_add hs, tsum_mul_left, hs.tsum_eq_zero_add]
    simp [momentV]
  have hq : q^3/q^2 = q := by
    field_simp
  rw [endpointBudget, signedMoment_vector_field hq0 hq1, hq, hD]
  field_simp; ring

theorem endpointBudget_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : L2) :
    0 ≤ endpointBudget q hq0 hq1 z := by
  rw [endpointBudget_eq_gradient hq0 hq1]
  exact add_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

/-- Discrete Cauchy–Schwarz on the first k+1 increments. -/
theorem endpointBudget_coord_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : L2) (k : ℕ) :
    (momentV q z k)^2 / ((k : ℝ)+1) ≤ endpointBudget q hq0 hq1 z := by
  let v := momentV q z
  let g : ℕ → ℝ
    | 0 => v 0
    | n+1 => v (n+1) - v n
  have hgs : Summable fun n : ℕ => (g n)^2 := by
    rw [← summable_nat_add_iff 1]
    exact endpoint_diff_sq_summable hq0 hq1 z
  have hg : ∀ k : ℕ, (∑ j ∈ Finset.range (k+1), g j) = v k := by
    intro n
    induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change v n + (v (n+1) - v n) = v (n+1)
      ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k+1)) g (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hcs
  rw [hg k] at hcs
  have hsum : (∑ j ∈ Finset.range (k+1), (g j)^2) ≤ ∑' j : ℕ, (g j)^2 :=
    hgs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).2
  have hgt : (∑' j : ℕ, (g j)^2) = endpointBudget q hq0 hq1 z := by
    rw [hgs.tsum_eq_zero_add, endpointBudget_eq_gradient hq0 hq1]
    simp [g, v, momentV]
  rw [← hgt]
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum (by positivity))

/-- The endpoint gradient budget is integrable in time, uniformly on proper
compact subintervals of a preterminal solution. -/
theorem endpointBudget_spacetime_bound {q T : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution (q^3) T Z) :
    ∃ C ≥ 0, ∀ S ∈ Ico 0 T, (∫ t in (0 : ℝ)..S, endpointBudget q hq0 hq1 (Z t)) ≤ C := by
  let μ := q^3
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμ1 : μ ≤ 1 := pow_le_one₀ hq0.le hq1.le
  let s := Real.sqrt μ
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hqs : q^2 < s := by
    apply lt_of_not_ge
    intro h
    have hsq := pow_le_pow_left₀ (show 0 ≤ s from hs.le) h 2
    rw [show s^2 = μ from Real.sq_sqrt hμ.le] at hsq
    have hp : q^4 < q^3 := by
      rw [pow_succ q 3]
      exact mul_lt_of_lt_one_right (by positivity) hq1
    change μ ≤ (q^2)^2 at hsq
    rw [show (q^2)^2 = q^4 by ring] at hsq
    exact (not_lt_of_ge hsq) hp
  let M := ‖Z 0‖
  have hM : 0 ≤ M := norm_nonneg _
  let B := M * (∑' k : ℕ, (q^2/s)^k)
  have hB : 0 ≤ B := mul_nonneg hM (tsum_nonneg fun k => by positivity)
  let m := signedMoment q hq0.le hq1
  have hm (t : ℝ) (ht : t ∈ Ico 0 T) : |m (Z t)| ≤ B :=
    abs_signedMoment_le hq0.le hq1 hs hqs _ (fun k => moment_site_abs hμ hμ1 hZ ht k)
  let c := 2/q
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let Tmax := max T 0
  refine ⟨2*M^2*Tmax+2*c*B, by positivity, ?_⟩
  intro S hS
  have hi : Icc 0 S ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt hS.2⟩
  have hCont : ContinuousOn Z (Icc 0 S) :=
    fun t ht => ((hZ t (hi ht)).mono hi).continuousWithinAt
  have hBudget : IntervalIntegrable (fun t => endpointBudget q hq0 hq1 (Z t))
      MeasureTheory.volume 0 S :=
    ((endpointBudget_continuous hq0 hq1).comp_continuousOn hCont).intervalIntegrable_of_Icc hS.1
  have hFc : ContinuousOn (fun t => m (F μ (Z t))) (Icc 0 S) :=
    m.continuous.comp_continuousOn ((continuous_F hμ.le hμ1).comp_continuousOn hCont)
  have hFint : IntervalIntegrable (fun t => m (F μ (Z t))) MeasureTheory.volume 0 S :=
    hFc.intervalIntegrable_of_Icc hS.1
  have hFTC : (∫ t in (0 : ℝ)..S, m (F μ (Z t))) = m (Z S)-m (Z 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS.1
      (m.continuous.comp_continuousOn hCont) _ hFint
    intro t ht
    have htc : t ∈ Icc 0 S := ⟨ht.1.le, ht.2.le⟩
    exact (signedMoment_hasDerivWithinAt hq0.le hq1 ((hZ t (hi htc)).mono hi)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hConst : IntervalIntegrable (fun _ : ℝ => 2*M^2) MeasureTheory.volume 0 S :=
    continuous_const.intervalIntegrable 0 S
  have hFI := hFint.const_mul c
  have hIneq := intervalIntegral.integral_mono_on hS.1 hBudget (hConst.sub hFI)
    (fun t ht => by
      have hk := moment_site_abs hμ hμ1 hZ (hi ht) 0
      simp only [pow_zero, one_mul] at hk
      have hzsq : (Z t 0)^2 ≤ M^2 := by
        rw [← sq_abs (Z t 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hk 2
      change 2*(Z t 0)^2 - c*m (F μ (Z t)) ≤ 2*M^2 - c*m (F μ (Z t))
      linarith only [hzsq])
  rw [intervalIntegral.integral_sub hConst hFI, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul, hFTC] at hIneq
  have hBS := (abs_le.mp (hm S hS)).1
  have hB0 := (abs_le.mp (hm 0 (hi (left_mem_Icc.mpr hS.1)))).2
  have hST : S ≤ Tmax := hS.2.le.trans (le_max_left _ _)
  have hx := mul_le_mul_of_nonneg_right hST (show 0 ≤ 2 * M^2 by positivity)
  have hy := mul_le_mul_of_nonneg_left (sub_le_sub hB0 hBS) hc
  nlinarith only [hIneq, hx, hy]

end Obukhov
