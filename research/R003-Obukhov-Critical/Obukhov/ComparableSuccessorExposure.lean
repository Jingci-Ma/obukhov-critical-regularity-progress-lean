import Obukhov.PhysicalSaturation

open Set MeasureTheory
noncomputable section
namespace Obukhov

/-- The finite-interval Hölder bound with exponent three, proved by the
tangent inequality for the third power. -/
theorem exposure_integral_cube_le {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (∫ t in a..b, f t)^3 ≤ (b-a)^2*(∫ t in a..b, (f t)^3) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  let J : ℝ := ∫ t in a..b, f t
  let K : ℝ := ∫ t in a..b, (f t)^3
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab'
  let c := J/L
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab h0
  have hc0 : 0 ≤ c := div_nonneg hJ0 hL.le
  have hpt (t : ℝ) (ht : t ∈ Icc a b) : (3*c^2)*f t ≤ (f t)^3+2*c^3 := by
    have hf0 := h0 t ht
    have hn : 0 ≤ f t+2*c := by positivity
    nlinarith only [mul_nonneg (sq_nonneg (f t-c)) hn]
  have hI : IntervalIntegrable f volume a b := hc.intervalIntegrable_of_Icc hab
  have hpowI : IntervalIntegrable (fun t => (f t)^3) volume a b := (hc.pow 3).intervalIntegrable_of_Icc hab
  have hkI : IntervalIntegrable (fun _ : ℝ => 2*c^3) volume a b := continuous_const.intervalIntegrable a b
  have hh := intervalIntegral.integral_mono_on hab (hI.const_mul (3*c^2)) (hpowI.add hkI) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hpowI hkI,
    intervalIntegral.integral_const, smul_eq_mul] at hh
  change (3*c^2)*J ≤ K+L*(2*c^3) at hh
  have hJ : J = L*c := by dsimp [c]; field_simp [hL.ne']
  change J^3 ≤ L^2*K
  rw [hJ] at hh ⊢
  have hmid : L*c^3 ≤ K := by linarith only [hh]
  rw [mul_pow,pow_succ L 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left hmid (pow_nonneg hL.le _)

/-- A continuous cap on exposure at shell k, agreeing with the full
negative exposure wherever the successor is at least ε times as large. -/
def comparableSuccessor (ε : ℝ) (Z : L2) (k : ℕ) : ℝ :=
  min (negPart Z k) (|Z (k+1)|/ε)

/-- The comparable-successor contribution obeys a cubic time budget on
every proper interval. This does not assume constant signs, and the
continuous cap does not incur costs for crossing the comparison level. -/
theorem comparable_successor_exposure_cube {μ T a b ε : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
    2*ε^2*(r^(k+3))^2*(∫ u in a..b, comparableSuccessor ε (Z u) (k+2))^3 ≤
      (b-a)^2*M^2 := by
  intro r M
  let p := r^(k+3)
  let g := fun u => comparableSuccessor ε (Z u) (k+2)
  let F := fun u => 2*negPart (Z u) (k+2)*(p*Z u (k+3))^2
  let A := 2*ε^2*p^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZc : ContinuousOn Z (Icc 0 b) := fun t ht =>
    ((hZ t ⟨ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc 0 b ⊆ Ico 0 T from fun _ hu => ⟨hu.1,hu.2.trans_lt hb⟩)).continuousWithinAt
  have hi (n : ℕ) : ContinuousOn (fun u => Z u n) (Icc 0 b) :=
    (coord n).continuous.comp_continuousOn hZc
  have hneg : ContinuousOn (fun u => negPart (Z u) (k+2)) (Icc 0 b) := by
    unfold negPart
    have hmax : Continuous (fun xy : ℝ × ℝ => max xy.1 xy.2) := continuous_fst.max continuous_snd
    exact hmax.comp_continuousOn ((hi _).neg.prodMk continuousOn_const)
  have hgc : ContinuousOn g (Icc 0 b) := by
    unfold g comparableSuccessor
    have hmin : Continuous (fun xy : ℝ × ℝ => min xy.1 xy.2) := continuous_fst.min continuous_snd
    exact hmin.comp_continuousOn (hneg.prodMk ((hi (k+3)).abs.div_const ε))
  have hFc : ContinuousOn F (Icc 0 b) :=
    ((continuousOn_const.mul hneg).mul ((continuousOn_const.mul (hi (k+3))).pow 2))
  have h0 (u : ℝ) : 0 ≤ g u :=
    le_min (le_max_right _ _) (div_nonneg (abs_nonneg _) hε.le)
  have hpt (u : ℝ) : A*(g u)^3 ≤ F u := by
    have h1 : g u ≤ negPart (Z u) (k+2) := min_le_left _ _
    have h2 : ε*g u ≤ |Z u (k+3)| := by
      have hh : g u ≤ |Z u (k+3)|/ε := min_le_right _ _
      exact mul_comm (g u) ε ▸ (le_div_iff₀ hε).1 hh
    have hsq := pow_le_pow_left₀ (mul_nonneg hε.le (h0 u)) h2 2
    rw [sq_abs] at hsq
    have hh := mul_le_mul hsq h1 (h0 u) (sq_nonneg _)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*p^2 by positivity)
    dsimp [A,F]
    convert hh' using 1 <;> ring
  have hsupp : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hcomp := exposure_integral_cube_le hab (hgc.mono hsupp) (fun t _ => h0 t)
  have hfi : IntervalIntegrable F volume a b := (hFc.mono hsupp).intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable (fun u => (g u)^3) volume a b :=
    ((hgc.mono hsupp).pow 3).intervalIntegrable_of_Icc hab
  have hbudget := intervalIntegral.integral_mono_on (μ := volume) hab (hgi.const_mul A) hfi
    (fun u _ => hpt u)
  rw [intervalIntegral.integral_const_mul] at hbudget
  have hjoin := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) ((hFc.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc ha) hfi
  have hab0 : 0 ≤ b := ha.trans hab
  have hflux := (physical_suffix_flux_variation hμ0.le hμ1 hZ ⟨hab0,hb⟩ k).1
  change (∫ u in 0..b, F u) ≤ M^2 at hflux
  have hnon : 0 ≤ ∫ u in 0..a, F u :=
    intervalIntegral.integral_nonneg ha (fun t _ => by have := le_max_right (-(Z t (k+2))) (0:ℝ); unfold F; positivity)
  have hflux' : (∫ u in a..b, F u) ≤ M^2 := by linarith only [hjoin,hflux,hnon]
  have hAint : A*(∫ u in a..b, (g u)^3) ≤ M^2 := hbudget.trans hflux'
  change A*(∫ u in a..b, g u)^3 ≤ (b-a)^2*M^2
  calc
    _ ≤ A*((b-a)^2*(∫ u in a..b, (g u)^3)) := mul_le_mul_of_nonneg_left hcomp hA
    _ = (b-a)^2*(A*(∫ u in a..b, (g u)^3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hAint (sq_nonneg _)


/-- Actual exposure not charged by the comparable-successor budget equals
the exposure excess on the depleted-successor phase. -/
theorem exposure_split_comparable_depleted {μ T a b ε : ℝ}
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) :
    (∫ u in a..b, negPart (Z u) k) =
      (∫ u in a..b, comparableSuccessor ε (Z u) k) +
      ∫ u in a..b, max (negPart (Z u) k - |Z u (k+1)|/ε) 0 := by
  have hZc : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ hu => ⟨ha.trans hu.1,hu.2.trans_lt hb⟩)).continuousWithinAt
  have hi (n : ℕ) : ContinuousOn (fun u => Z u n) (Icc a b) :=
    (coord n).continuous.comp_continuousOn hZc
  have hmax : Continuous (fun xy : ℝ × ℝ => max xy.1 xy.2) := continuous_fst.max continuous_snd
  have hmin : Continuous (fun xy : ℝ × ℝ => min xy.1 xy.2) := continuous_fst.min continuous_snd
  have hneg : ContinuousOn (fun u => negPart (Z u) k) (Icc a b) :=
    hmax.comp_continuousOn ((hi k).neg.prodMk continuousOn_const)
  have hs := (hi (k+1)).abs.div_const ε
  have hg : ContinuousOn (fun u => comparableSuccessor ε (Z u) k) (Icc a b) :=
    hmin.comp_continuousOn (hneg.prodMk hs)
  have hd : ContinuousOn (fun u => max (negPart (Z u) k - |Z u (k+1)|/ε) 0) (Icc a b) :=
    hmax.comp_continuousOn ((hneg.sub hs).prodMk continuousOn_const)
  rw [← intervalIntegral.integral_add (hg.intervalIntegrable_of_Icc hab)
    (hd.intervalIntegrable_of_Icc hab)]
  apply intervalIntegral.integral_congr
  intro t _
  change negPart (Z t) k = min (negPart (Z t) k) (|Z t (k+1)|/ε) + max (negPart (Z t) k - |Z t (k+1)|/ε) 0
  by_cases h : negPart (Z t) k ≤ |Z t (k+1)|/ε
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · have hl := le_of_not_ge h
    rw [min_eq_right hl, max_eq_left (sub_nonneg.mpr hl)]
    ring

end Obukhov
