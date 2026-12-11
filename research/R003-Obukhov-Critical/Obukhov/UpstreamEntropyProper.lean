import Obukhov.UpstreamYoung
import Obukhov.UpstreamLogTerminal

open Set Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section
namespace Obukhov

def upstreamEntropyDensity (r w ε : ℝ) (k : ℕ) (U : ℕ → ℝ) : ℝ :=
  (Real.sqrt (w * (|U (k+1)| + ε)) -
    r * |U (k+2)| / Real.sqrt (w * (|U (k+1)| + ε))) ^ 2 +
  (|U k| - U k * U (k+1) / (|U (k+1)| + ε)) / w

def upstreamEntropyAccum (q r w ε : ℝ) (n : ℕ) (Z : ℝ → ℕ → ℝ) (S : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..S, ∑ k ∈ Finset.range n, q ^ k * upstreamEntropyDensity r w ε k (Z t)

theorem upstreamEntropyDensity_nonneg {r w ε : ℝ} (hw : 0 < w) (hε : 0 < ε)
    (k : ℕ) (U : ℕ → ℝ) : 0 ≤ upstreamEntropyDensity r w ε k U := by
  unfold upstreamEntropyDensity
  exact add_nonneg (sq_nonneg _) (div_nonneg (upstream_orientation_residual_nonneg _ _ _ hε) hw.le)

theorem upstreamEntropyDensity_continuousOn {r w ε : ℝ}
    (hw : 0 < w) (hε : 0 < ε) {s : Set ℝ} {U : ℝ → ℕ → ℝ}
    (hcont : ∀ k, ContinuousOn (fun x => U x k) s) (k : ℕ) :
    ContinuousOn (fun x => upstreamEntropyDensity r w ε k (U x)) s := by
  unfold upstreamEntropyDensity
  have hden (x : ℝ) (_ : x ∈ s) : |U x (k+1)| + ε ≠ 0 := by positivity
  have hs (x : ℝ) (_ : x ∈ s) :
      Real.sqrt (w * (|U x (k+1)| + ε)) ≠ 0 := by positivity
  have h1 : ContinuousOn (fun x => r * |U x (k+2)| /
      Real.sqrt (w * (|U x (k+1)| + ε))) s := by
    apply ContinuousOn.div _ _ hs <;> fun_prop
  have h2 : ContinuousOn (fun x => U x k * U x (k+1) / (|U x (k+1)| + ε)) s := by
    apply ContinuousOn.div _ _ hden <;> fun_prop
  exact ((((continuousOn_const.mul ((hcont (k+1)).abs.add continuousOn_const)).sqrt.sub h1).pow
    2)).add (((hcont k).abs.sub h2).div_const w)

private theorem upstreamEntropy_cont {q r w ε : ℝ} (hw : 0 < w) (hε : 0 < ε)
    (n : ℕ) {s : Set ℝ} {U : ℝ → ℕ → ℝ}
    (hcont : ∀ k, ContinuousOn (fun x => U x k) s) :
    ContinuousOn (fun x => ∑ k ∈ Finset.range n,
      q^k * upstreamEntropyDensity r w ε k (U x)) s :=
  continuousOn_finset_sum _ fun k _ =>
    continuousOn_const.mul (upstreamEntropyDensity_continuousOn hw hε hcont k)

private theorem upstreamEntropy_nonneg {q r w ε : ℝ} (hq : 0 ≤ q) (hw : 0 < w)
    (hε : 0 < ε) (n : ℕ) (U : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.range n, q ^ k * upstreamEntropyDensity r w ε k U :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hq k)
    (upstreamEntropyDensity_nonneg hw hε k U)

theorem upstreamEntropyAccum_mono_index {q r w ε S : ℝ} (hq : 0 ≤ q)
    (hw : 0 < w) (hε : 0 < ε) (hS : 0 ≤ S) {U : ℝ → ℕ → ℝ}
    (hcont : ∀ k, ContinuousOn (fun x => U x k) (Icc 0 S)) :
    Monotone (fun n => upstreamEntropyAccum q r w ε n U S) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold upstreamEntropyAccum
  apply intervalIntegral.integral_mono_on hS
  · exact (by simpa [uIcc_of_le hS] using upstreamEntropy_cont hw hε n hcont :
        ContinuousOn _ (uIcc 0 S)).intervalIntegrable
  · exact (by simpa [uIcc_of_le hS] using upstreamEntropy_cont hw hε (n+1) hcont :
        ContinuousOn _ (uIcc 0 S)).intervalIntegrable
  · intro t _
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hq n)
      (upstreamEntropyDensity_nonneg hw hε n (U t)))

theorem upstreamEntropyAccum_mono_time {q r w ε S T : ℝ} (hq : 0 ≤ q)
    (hw : 0 < w) (hε : 0 < ε) (hS : 0 ≤ S) (hST : S ≤ T)
    (n : ℕ) {U : ℝ → ℕ → ℝ}
    (hcont : ∀ k, ContinuousOn (fun x => U x k) (Icc 0 T)) :
    upstreamEntropyAccum q r w ε n U S ≤ upstreamEntropyAccum q r w ε n U T := by
  let f : ℝ → ℝ := fun x => ∑ k ∈ Finset.range n,
    q^k * upstreamEntropyDensity r w ε k (U x)
  have hc : ContinuousOn f (Icc 0 T) := upstreamEntropy_cont hw hε n hcont
  have h0 : IntervalIntegrable f volume 0 S :=
    (by simpa [uIcc_of_le hS] using hc.mono (Icc_subset_Icc_right hST) :
      ContinuousOn f (uIcc 0 S)).intervalIntegrable
  have h1 : IntervalIntegrable f volume S T :=
    (by simpa [uIcc_of_le hST] using hc.mono (Icc_subset_Icc_left hS) :
      ContinuousOn f (uIcc S T)).intervalIntegrable
  unfold upstreamEntropyAccum
  change (∫ x in 0..S, f x) ≤ ∫ x in 0..T, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hST
    (fun x _ => upstreamEntropy_nonneg hq hw hε n (U x)))


private theorem upstreamYoungPrimitive_eq_log (ε v : ℝ) :
    upstreamYoungPrimitive ε v = upstreamLogPrimitive ε v := by
  simp [upstreamYoungPrimitive, upstreamLogPrimitive, one_div]

theorem upstreamEntropy_finite_balance_proper {μ q T S ε : ℝ}
    (hμ : 0 < μ) (hq : 0 < q) (hqμ : q^3 = μ) (hε : 0 < ε)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hS : 0 ≤ S) (hST : S < T) (n : ℕ) :
    upstreamEntropyAccum q (Real.sqrt μ) (Real.sqrt q) ε n (fun t k => Z t k) S =
    upstreamYoungPotential q (Real.sqrt q) ε n (Z S) -
      upstreamYoungPotential q (Real.sqrt q) ε n (Z 0) +
    (∫ t in (0 : ℝ)..S, upstreamYoungBoundary q (Real.sqrt q) 0 (Z t)) -
    (∫ t in (0 : ℝ)..S, upstreamYoungBoundary q (Real.sqrt q) n (Z t)) +
      (∑ k ∈ Finset.range n, q^k) * Real.sqrt q * ε * S := by
  let r := Real.sqrt μ
  let w := Real.sqrt q
  have hw : 0 < w := Real.sqrt_pos.2 hq
  let U : ℝ → ℕ → ℝ := fun t k => Z t k
  have hc (k : ℕ) : ContinuousOn (fun t => U t k) (Icc 0 S) := by
    intro t ht
    exact (hasDerivWithinAt_coord ((hZ t ⟨ht.1, ht.2.trans_lt hST⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt hST⟩)) k).continuousWithinAt
  have hD := upstreamEntropy_cont (q := q) (r := r) (U := U) hw hε n hc
  have hDi : IntervalIntegrable (fun t => ∑ k ∈ Finset.range n,
        q^k * upstreamEntropyDensity r w ε k (U t)) volume 0 S :=
    (by simpa [uIcc_of_le hS] using hD :
      ContinuousOn _ (uIcc 0 S)).intervalIntegrable
  have hB (m : ℕ) : IntervalIntegrable (fun t => upstreamYoungBoundary q w m (Z t))
      volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hS]
    change ContinuousOn (fun t => upstreamYoungBoundary q w m (U t)) _
    unfold upstreamYoungBoundary
    fun_prop
  let C := (∑ k ∈ Finset.range n, q^k) * w * ε
  have hCi : IntervalIntegrable (fun _ : ℝ => C) volume 0 S :=
    continuous_const.intervalIntegrable _ _
  have hlocal (t : ℝ) :
      upstreamYoungResidual q r w ε n (Z t) =
      (∑ k ∈ Finset.range n, q^k * upstreamEntropyDensity r w ε k (U t)) - C := by
    unfold upstreamYoungResidual upstreamEntropyDensity C
    dsimp [U]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have H := upstream_young_preterminal_window hμ hq hqμ hZ (a := 0) le_rfl hS hST n hε
  change (∫ t in (0 : ℝ)..S, upstreamYoungResidual q r w ε n (Z t) -
      upstreamYoungBoundary q w 0 (Z t) + upstreamYoungBoundary q w n (Z t)) = _ at H
  simp_rw [hlocal] at H
  rw [intervalIntegral.integral_add ((hDi.sub hCi).sub (hB 0)) (hB n),
    intervalIntegral.integral_sub (hDi.sub hCi) (hB 0),
    intervalIntegral.integral_sub hDi hCi, intervalIntegral.integral_const] at H
  simp only [sub_zero, smul_eq_mul] at H
  change upstreamEntropyAccum q r w ε n U S = _
  unfold upstreamEntropyAccum
  change _ = _ - _ + _ - _ + C * S
  linarith


/-- The logarithmic functional, including the constant normalization of the geometric entropy. -/
def upstreamEntropyPotential (q ε : ℝ) (V : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, q^k * upstreamLogPrimitive ε (V (k+1))) / Real.sqrt q

/-- Proper-time limit of the growing nonnegative entropy sums. This does not
take either the terminal-time or zero-regularization limit. -/
theorem upstreamEntropyAccum_tendsto_proper {μ q T S ε : ℝ}
    (hμ : 0 < μ) (hq : 0 < q) (hq1 : q < 1) (hqμ : q^3 = μ) (hε : 0 < ε)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hS : 0 ≤ S) (hST : S < T) :
    Tendsto (fun n => upstreamEntropyAccum q (Real.sqrt μ) (Real.sqrt q) ε n
      (fun t k => Z t k) S) atTop
      (𝓝 (upstreamEntropyPotential q ε (Z S) - upstreamEntropyPotential q ε (Z 0) +
        (∫ t in (0 : ℝ)..S, upstreamYoungBoundary q (Real.sqrt q) 0 (Z t)) +
        (1-q)⁻¹ * Real.sqrt q * ε * S)) := by
  let w := Real.sqrt q
  have hw : 0 < w := Real.sqrt_pos.2 hq
  have hc : ContinuousOn Z (Icc 0 S) := fun t ht =>
    ((hZ t ⟨ht.1, ht.2.trans_lt hST⟩).mono
      (fun _ hu => ⟨hu.1, hu.2.trans_lt hST⟩)).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hcap (t : ℝ) (ht : t ∈ Icc 0 S) (k : ℕ) : |Z t k| ≤ K :=
    (abs_apply_le _ _).trans (hK (mem_image_of_mem _ ht))
  have hK0 : 0 ≤ K := (abs_nonneg (Z 0 0)).trans (hcap 0 ⟨le_rfl, hS⟩ 0)
  have hpot (t : ℝ) (ht : t ∈ Icc 0 S) :
      Tendsto (fun n => upstreamYoungPotential q w ε n (Z t)) atTop
        (𝓝 (upstreamEntropyPotential q ε (Z t))) := by
    have hsing : Summable (fun k : ℕ => q^k * upstreamLogPrimitive ε (Z t (k+1))) := by
      apply Summable.of_norm_bounded (g := fun k => q^k * (K / ε))
        ((summable_geometric_of_lt_one hq.le hq1).mul_right _)
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq.le _),
        abs_upstreamLogPrimitive hε]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
      have hp : 0 < 1 + |Z t (k+1)| / ε := by positivity
      have hm := div_le_div_of_nonneg_right (hcap t ht (k+1)) hε.le
      linarith [Real.log_le_sub_one_of_pos hp]
    have htend := hsing.hasSum.tendsto_sum_nat.div_const w
    convert htend using 1
    funext n
    unfold upstreamYoungPotential
    simp_rw [upstreamYoungPrimitive_eq_log, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  let C := K/w + (w + q/w)*K
  have hBcont (n : ℕ) : IntervalIntegrable (fun t => upstreamYoungBoundary q w n (Z t))
      volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hS]
    have hcoord (k : ℕ) : ContinuousOn (fun t => Z t k) (Icc 0 S) :=
      (coord k).continuous.comp_continuousOn hc
    unfold upstreamYoungBoundary
    fun_prop
  have hB0 (n : ℕ) : 0 ≤ ∫ t in (0 : ℝ)..S, upstreamYoungBoundary q w n (Z t) :=
    intervalIntegral.integral_nonneg hS fun t _ => by
      unfold upstreamYoungBoundary
      positivity
  have hBup (n : ℕ) :
      (∫ t in (0 : ℝ)..S, upstreamYoungBoundary q w n (Z t)) ≤ q^n * (C * S) := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..S, q^n * C := by
        apply intervalIntegral.integral_mono_on hS (hBcont n)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        unfold upstreamYoungBoundary C
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
        exact add_le_add (div_le_div_of_nonneg_right (hcap t ht n) hw.le)
          (mul_le_mul_of_nonneg_left (hcap t ht (n+1)) (by positivity))
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hBvan : Tendsto (fun n => ∫ t in (0 : ℝ)..S,
      upstreamYoungBoundary q w n (Z t)) atTop (𝓝 0) := by
    apply squeeze_zero hB0 hBup
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (C*S)
  have hgeo0 : Tendsto (fun n => ∑ k ∈ Finset.range n, q^k) atTop (𝓝 ((1-q)⁻¹)) :=
    (hasSum_geometric_of_lt_one hq.le hq1).tendsto_sum_nat
  have hgeo := Tendsto.mul_const S (Tendsto.mul_const ε (Tendsto.mul_const w hgeo0))
  simp_rw [upstreamEntropy_finite_balance_proper hμ hq hqμ hε hZ hS hST]
  simpa [w] using
    ((((hpot S ⟨hS, le_rfl⟩).sub (hpot 0 ⟨le_rfl, hS⟩)).add_const
      (∫ t in (0 : ℝ)..S, upstreamYoungBoundary q w 0 (Z t))).sub hBvan).add hgeo

end Obukhov
