import Obukhov.MacroscopicExposureSeparation
import Obukhov.TerminalDefectExposure

/-! A nonzero terminal defect cannot accumulate a linear shell exposure
late unless the shell is logarithmically far ahead of the physical front. -/
open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

private theorem logarithmic_gap_of_power_budget {r x K : ℝ} {d : ℕ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x) (hK : 0 < K)
    (h : (r^d)^3*x^4 ≤ K) :
    (4*Real.log x-Real.log K)/(3*(-Real.log r)) ≤ (d : ℝ) := by
  have hpos : 0 < (r^d)^3*x^4 := by positivity
  have hl := Real.strictMonoOn_log.monotoneOn (show (r^d)^3*x^4 ∈ Ioi (0:ℝ) from hpos)
    (show K ∈ Ioi (0:ℝ) from hK) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  have hden : 0 < 3*(-Real.log r) := by
    have := Real.log_neg hr hr1
    linarith
  apply (div_le_iff₀ hden).2
  norm_num at hl
  linarith

private theorem exposure_integral_add {μ T a b : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) :
    (∫ u in 0..a, negPart (Z u) k) + (∫ u in a..b, negPart (Z u) k) =
      ∫ u in 0..b, negPart (Z u) k := by
  have hZc : ContinuousOn Z (Icc 0 b) := fun t ht =>
    ((hZ t ⟨ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc 0 b ⊆ Ico 0 T from fun _ hu => ⟨hu.1,hu.2.trans_lt hb⟩)).continuousWithinAt
  have hf : ContinuousOn (fun u => negPart (Z u) k) (Icc 0 b) := by
    unfold negPart
    have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact hmax.comp_continuousOn (((coord k).continuous.comp_continuousOn hZc).neg.prodMk continuousOn_const)
  exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hf.mono (Icc_subset_Icc_right hab)).intervalIntegrable_of_Icc ha)
    ((hf.mono (Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc hab)

/-- For any prescribed fraction ε of the critical linear exposure, there
is a constant K such that, under a physical defect, every sufficiently
high shell either has already acquired at least (1−ε) of that exposure by
a macroscopic crossing, or lies logarithmically many shells to its right.
The coefficient of log j in the separation is 4/(3 |log √μ|). -/
theorem physical_defect_logarithmic_preheat_lead {μ T level ε : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hdef : ‖W‖ < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖)
    (hlevel0 : 0 < level)
    (hlevel : level ≤ ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2)
    (hε0 : 0 < ε)
    {a : ℝ} (ha0 : 0 < a) (har : Real.sqrt μ < a^2) (ha1 : a^2 < 1) :
    let r := Real.sqrt μ
    let L := fun j : ℕ => ((j+4 : ℕ) : ℝ)*(-Real.log μ)/2
    ∃ K > 0, ∀ᶠ j : ℕ in atTop, ∀ i ≤ j, ∀ s ∈ Ico 0 T,
      level ≤ μ^(i+3)*frozenTailEnergy μ (i+3) (Z s) →
      (1-ε)*L j < (∫ u in 0..s, negPart (Z u) (j+3)) ∨
      (4*Real.log (ε*L j)-Real.log K)/(3*(-Real.log r)) ≤ ((j-i : ℕ) : ℝ) := by
  intro r L
  let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let C := M^3*(5+r)/r
  let G := 2*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹/(r*level^2)
  let K := max 1 (G^3*C)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := Real.sqrt_pos.mpr hμ0
  have hr1 : r < 1 := by dsimp [r]; simpa using (Real.sqrt_lt_sqrt hμ0.le hμ1)
  have hlog : 0 < -Real.log μ := neg_pos.mpr (Real.log_neg hμ0 hμ1)
  refine ⟨K,hK,?_⟩
  have hh := (tendsto_add_atTop_nat 3).eventually (eventually_late_exposure_gt_of_physical_defect hμ0 hμ1.le hT hZ hW
    (s := 0) ⟨le_rfl,hT⟩ hdef 0)
  filter_upwards [hh] with j hj
  have hL : 0 < L j := by dsimp [L]; positivity
  obtain ⟨t,ht,hJ⟩ := hj
  have hJ' : L j < ∫ u in 0..t, negPart (Z u) (j+3) := by
    simpa only [L, add_zero, Nat.add_assoc] using hJ
  intro i hij s hs hsL
  by_cases hpre : (1-ε)*L j < ∫ u in 0..s, negPart (Z u) (j+3)
  · exact Or.inl hpre
  · refine Or.inr ?_
    have hpre' := le_of_not_gt hpre
    have hst : s ≤ t := by
      by_contra! hts
      have hsum := exposure_integral_add hZ ht.1 hts.le hs.2 (j+3)
      have hnon : 0 ≤ ∫ u in t..s, negPart (Z u) (j+3) :=
        intervalIntegral.integral_nonneg hts.le (fun _ _ => le_max_right _ _)
      have hle : (1-ε)*L j ≤ L j :=
        mul_le_of_le_one_left hL.le (by linarith [hε0.le])
      linarith only [hsum,hnon,hpre',hJ',hle]
    have hsum := exposure_integral_add hZ hs.1 hst ht.2 (j+3)
    have hlate : ε*L j ≤ ∫ u in s..t, negPart (Z u) (j+3) := by
      nlinarith only [hpre',hJ',hsum]
    have hb := exposure_after_macroscopic_level_fourth hμ0 hμ1 hT hZ hW
      hlevel0 hlevel hs ⟨hst,ht.2⟩ i j hij hsL ha0 har ha1
    change ((∫ u in s..t, negPart (Z u) (j+3))*r^(j-i))^4 ≤ G^3*C*r^(j-i) at hb
    have hd : 0 < r^(j-i) := pow_pos hr _
    have he := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hε0.le hL.le) hd.le)
      (mul_le_mul_of_nonneg_right hlate hd.le) 4
    have hscl : ((ε*L j)*r^(j-i))^4 ≤ K*r^(j-i) :=
      he.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le))
    have hpoly : (r^(j-i))^3*(ε*L j)^4 ≤ K := by
      apply (le_of_mul_le_mul_right ?_ hd)
      convert hscl using 1
      ring
    exact logarithmic_gap_of_power_budget hr hr1 (mul_pos hε0 hL) hK hpoly

end Obukhov
