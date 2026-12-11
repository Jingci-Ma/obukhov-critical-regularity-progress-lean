import Obukhov.ExposureSummability

/-! Signed weighted moments. -/

open scoped InnerProductSpace
open Set

noncomputable section
namespace Obukhov

private def momentBasis (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : L2 :=
  ⟨fun k => (q^2)^k, (memℓp_two_iff _).mpr (by
    have h : 0 ≤ (q^2)^2 := by positivity
    have h' : (q^2)^2 < 1 := by
      have hq : q^2 < 1 := by nlinarith
      nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq.le)]
    apply (summable_geometric_of_lt_one h h').congr
    intro k
    simp only [← pow_mul]
    congr 1
    ring)⟩

def signedMoment (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : L2 →L[ℝ] ℝ :=
  -(innerSL ℝ (momentBasis q hq0 hq1))

theorem signedMoment_apply {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (z : L2) :
    signedMoment q hq0 hq1 z = -(∑' k : ℕ, (q^2)^k * z k) := by
  change -⟪momentBasis q hq0 hq1, z⟫_ℝ = _
  rw [lp.inner_eq_tsum]
  simp [momentBasis, mul_comm]

theorem signedMoment_hasDerivWithinAt {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {Z : ℝ → L2} {Z' : L2} {s : Set ℝ}
    (h : HasDerivWithinAt Z Z' s t) :
    HasDerivWithinAt (fun u => signedMoment q hq0 hq1 (Z u))
      (signedMoment q hq0 hq1 Z') s t := by
  simpa [Function.comp_def] using (signedMoment q hq0 hq1).hasFDerivAt.comp_hasDerivWithinAt t h

def momentV (q : ℝ) (z : L2) (k : ℕ) : ℝ := q^k * z k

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

theorem signedMoment_vector_field {μ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : L2) :
    signedMoment q hq0.le hq1 (F μ z) =
      q * (∑' k : ℕ, momentV q z k * momentV q z (k+1)) -
      (μ/q^2) * ((∑' k : ℕ, (momentV q z k)^2) - z 0 ^ 2) := by
  rw [signedMoment_apply]
  have hsq := momentV_sq_summable hq0.le hq1.le z
  have hcross := momentV_cross_summable hq0.le hq1.le z
  have hp : Summable (fun k : ℕ => (μ/q^2) * (momentV q z (k+1))^2) :=
    ((summable_nat_add_iff 1).2 hsq).mul_left _
  have hq : Summable (fun k : ℕ => q * momentV q z k * momentV q z (k+1)) := by
    simpa [mul_assoc] using hcross.mul_left q
  let W (k : ℕ) := (q^2)^k * prev z k * z k
  have hw_succ (k : ℕ) : W (k+1) = q * momentV q z k * momentV q z (k+1) := by
    simp only [W, momentV, prev_succ, pow_succ (q^2) k, pow_succ q k]
    have hpow : (q^2)^k = (q^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [hpow]
    ring
  have hw : Summable W := (summable_nat_add_iff 1).mp (hq.congr fun k => (hw_succ k).symm)
  have heq (k : ℕ) : (q^2)^k * F μ z k = (μ/q^2) * (momentV q z (k+1))^2 - W k := by
    rw [F_apply]
    unfold W momentV
    rw [pow_succ q k]
    have hpow : (q^2)^k = (q^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [hpow]
    field_simp
  simp_rw [heq]
  rw [hp.tsum_sub hw, tsum_mul_left, hw.tsum_eq_zero_add]
  have hw0 : W 0 = 0 := by simp [W]
  rw [hw0, zero_add]
  simp_rw [hw_succ, mul_assoc]
  rw [tsum_mul_left, hsq.tsum_eq_zero_add]
  simp [momentV]

/-- The dissipative part of the derivative, valid for arbitrary signs. -/
theorem signedMoment_vector_field_le {μ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : L2) :
    signedMoment q hq0.le hq1 (F μ z) ≤
      (μ/q^2) * z 0 ^ 2 - (μ/q^2 - q) * (∑' k : ℕ, (momentV q z k)^2) := by
  rw [signedMoment_vector_field hq0 hq1]
  have hsq := momentV_sq_summable hq0.le hq1.le z
  have hsucc := (summable_nat_add_iff 1).2 hsq
  have hcross := momentV_cross_summable hq0.le hq1.le z
  have hmid : ∑' k : ℕ, momentV q z k * momentV q z (k+1) ≤
      ∑' k : ℕ, (momentV q z k ^ 2 + momentV q z (k+1)^2) * (1/2) :=
    hcross.tsum_le_tsum (fun k => by nlinarith [sq_nonneg (momentV q z k - momentV q z (k+1))])
      ((hsq.add hsucc).mul_right _)
  rw [tsum_mul_right, hsq.tsum_add hsucc] at hmid
  have hcomp : ∑' k : ℕ, (momentV q z (k+1))^2 ≤ ∑' k : ℕ, (momentV q z k)^2 := by
    rw [hsq.tsum_eq_zero_add]
    linarith [sq_nonneg (momentV q z 0)]
  have hcross_le : (∑' k : ℕ, momentV q z k * momentV q z (k+1)) ≤
      ∑' k : ℕ, momentV q z k ^ 2 := by
    linarith only [hmid, hcomp]
  calc
    _ ≤ q * (∑' k : ℕ, momentV q z k ^ 2) - (μ/q^2) *
        ((∑' k : ℕ, momentV q z k ^ 2) - z 0 ^ 2) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hcross_le hq0.le) _
    _ = _ := by ring


/-- Geometrically weighted square norm. -/
def momentEnergy (q : ℝ) (z : L2) : ℝ := ∑' k : ℕ, (momentV q z k)^2

theorem momentEnergy_nonneg {q : ℝ} (z : L2) : 0 ≤ momentEnergy q z :=
  tsum_nonneg (fun _ => sq_nonneg _)

theorem momentEnergy_coord_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : L2) (k : ℕ) :
    (momentV q z k)^2 ≤ momentEnergy q z :=
  (momentV_sq_summable hq0 hq1 z).le_tsum k (fun _ _ => sq_nonneg _)

theorem momentEnergy_continuous {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Continuous (momentEnergy q) := by
  let w (k : ℕ) := (q^2)^k
  have hw : ∀ k, |w k| ≤ 1 := by
    intro k
    rw [abs_of_nonneg (show 0 ≤ w k by positivity)]
    exact pow_le_one₀ (sq_nonneg q) (pow_le_one₀ hq0 hq1)
  have he : ∀ z, momentEnergy q z = ⟪wmul w hw z, z⟫_ℝ := by
    intro z
    rw [inner_wmul]
    unfold momentEnergy
    congr 1
    funext k
    dsimp [momentV, w]
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    ring
  have hh : Continuous (fun z : L2 => ⟪wmul w hw z, z⟫_ℝ) :=
    (wmul w hw).continuous.inner continuous_id
  simpa only [← he] using hh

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

/-- For q³<μ the signed linear moment bounds geometric spacetime energy on
every compact proper subinterval, with a bound uniform up to the horizon. -/
theorem momentEnergy_spacetime_bound {μ q T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hd : q^3 < μ) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) :
    ∃ C ≥ 0, ∀ S ∈ Ico 0 T, (∫ t in (0 : ℝ)..S, momentEnergy q (Z t)) ≤ C := by
  let s := Real.sqrt μ
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hqs : q^2 < s := by
    apply lt_of_not_ge
    intro h
    have hsq := pow_le_pow_left₀ (show 0 ≤ s from hs.le) h 2
    rw [show s^2 = μ from Real.sq_sqrt hμ.le] at hsq
    have hpow : q^4 ≤ q^3 := by
      rw [pow_succ q 3]
      exact mul_le_of_le_one_right (by positivity) hq1.le
    nlinarith [show (q^2)^2 = q^4 by ring]
  let M := ‖Z 0‖
  have hM : 0 ≤ M := norm_nonneg _
  let B := M * (∑' k : ℕ, (q^2/s)^k)
  have hB : 0 ≤ B := mul_nonneg hM (tsum_nonneg fun k => by positivity)
  let m := signedMoment q hq0.le hq1
  have hm (t : ℝ) (ht : t ∈ Ico 0 T) : |m (Z t)| ≤ B :=
    abs_signedMoment_le hq0.le hq1 hs hqs _ (fun k => moment_site_abs hμ hμ1 hZ ht k)
  let c := μ/q^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let d := c - q
  have hdpos : 0 < d := by
    dsimp [d,c]
    apply sub_pos.mpr
    apply (lt_div_iff₀ (sq_pos_of_pos hq0)).2
    convert hd using 1; ring
  let Tmax := max T 0
  refine ⟨(2*B + c*M^2*Tmax)/d, by positivity, ?_⟩
  intro S hS
  have hi : Icc 0 S ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt hS.2⟩
  have hCont : ContinuousOn Z (Icc 0 S) :=
    fun t ht => ((hZ t (hi ht)).mono hi).continuousWithinAt
  have hEm : IntervalIntegrable (fun t => momentEnergy q (Z t)) MeasureTheory.volume 0 S :=
    ((momentEnergy_continuous hq0.le hq1.le).comp_continuousOn hCont).intervalIntegrable_of_Icc hS.1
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
  have hConst : IntervalIntegrable (fun _ : ℝ => c*M^2) MeasureTheory.volume 0 S :=
    continuous_const.intervalIntegrable 0 S
  have hEnergyInt := hEm.const_mul d
  have hIneq := intervalIntegral.integral_mono_on hS.1 hFint (hConst.sub hEnergyInt)
    (fun t ht => by
      have hk := moment_site_abs hμ hμ1 hZ (hi ht) 0
      simp only [pow_zero, one_mul] at hk
      have hzsq : (Z t 0)^2 ≤ M^2 := by
        rw [← sq_abs (Z t 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hk 2
      have hh := signedMoment_vector_field_le (μ := μ) hq0 hq1 (Z t)
      change m (F μ (Z t)) ≤ c*(Z t 0)^2-d*momentEnergy q (Z t) at hh
      linarith only [hh, mul_le_mul_of_nonneg_left hzsq hc])
  rw [hFTC, intervalIntegral.integral_sub hConst hEnergyInt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hIneq
  rw [intervalIntegral.integral_const_mul] at hIneq
  have hBS := (abs_le.mp (hm S hS)).1
  have hB0 := (abs_le.mp (hm 0 (hi (left_mem_Icc.mpr hS.1)))).2
  have hST : S ≤ Tmax := hS.2.le.trans (le_max_left _ _)
  apply (le_div_iff₀ hdpos).2
  have hx := mul_le_mul_of_nonneg_right hST (mul_nonneg hc (sq_nonneg M))
  nlinarith only [hIneq, hBS, hB0, hx]

end Obukhov
