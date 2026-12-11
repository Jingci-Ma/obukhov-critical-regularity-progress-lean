import Obukhov.MacroscopicFrontLower

open Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

/-- A physical suffix below the eventual defect can cross its level only
once upwards: if the boundary shell has already changed sign at a time
then the suffix is nonincreasing thereafter, so it is already above its
terminal lower bound. -/
theorem physical_suffix_persists_above_level {μ T level : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hlevel : level ≤ ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 - ‖W‖^2)
    {s : ℝ} (hs : s ∈ Ico 0 T) (k : ℕ)
    (hslevel : level ≤ μ^(k+3)*frozenTailEnergy μ (k+3) (Z s)) :
    ∀ t ∈ Ico s T, level ≤ μ^(k+3)*frozenTailEnergy μ (k+3) (Z t) := by
  let B := fun t => μ^(k+3)*frozenTailEnergy μ (k+3) (Z t)
  let y := fun t => (Real.sqrt μ)^(k+3)*Z t (k+3)
  have hp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
      (h : 0 ≤ Z a (k+2)) : 0 ≤ Z b (k+2) := by
    have hd (u : ℝ) (hu : u ∈ Icc a b) :=
      (hZ u ⟨ha.trans hu.1,hu.2.trans_lt hb⟩).mono
        (show Icc a b ⊆ Ico 0 T from fun _ hv => ⟨ha.trans hv.1,hv.2.trans_lt hb⟩)
    have hh := ahead_le hμ0.le hab hd k
    exact neg_nonpos.mp (hh.trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h) (Real.exp_nonneg _)))
  have hf {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
      B b-B a = ∫ t in a..b, 2*(-Z t (k+2))*(y t)^2 :=
    physical_suffix_flux_identity hμ0.le hμ1 hZ ha hab hb (k+2)
  intro t ht
  change level ≤ B t
  by_cases hn : 0 ≤ Z t (k+2)
  · haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
    have hmem : ∀ᶠ u in 𝓝[Ico 0 T] T, u ∈ Ico t T := by
      rw [nhdsWithin_Ico_eq_nhdsLT hT, ← nhdsWithin_Ico_eq_nhdsLT ht.2]
      exact eventually_mem_nhdsWithin
    have hL := terminal_physical_tail_limit hμ0.le hμ1 hZ hW (k+2)
    have hQ : (∑ j ∈ Finset.range (k+3), (W j)^2) ≤ ‖W‖^2 := by
      rw [norm_sq_eq_tsum]
      exact (summable_sq W).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have hAB : ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 -
        (∑ j ∈ Finset.range (k+3), (W j)^2) ≤ B t := by
      apply le_of_tendsto hL
      apply hmem.mono
      intro u hu
      have h := hf (hs.1.trans ht.1) hu.1 hu.2
      have hi : 0 ≤ ∫ v in t..u, -(2*(-Z v (k+2))*(y v)^2) :=
        intervalIntegral.integral_nonneg hu.1 (fun v hv => neg_nonneg.mpr
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (neg_nonpos.mpr (hp (hs.1.trans ht.1) hv.1 (hv.2.trans_lt hu.2) hn)))
            (sq_nonneg _)))
      rw [intervalIntegral.integral_neg] at hi
      linarith only [h,hi]
    linarith only [hlevel,hQ,hAB]
  · have h := hf hs.1 ht.1 ht.2
    have hi : 0 ≤ ∫ v in s..t, 2*(-Z v (k+2))*(y v)^2 :=
      intervalIntegral.integral_nonneg ht.1 (fun v hv => by
        have hnv : 0 ≤ -(Z v (k+2)) := neg_nonneg.mpr (le_of_not_ge
          (fun h => hn (hp (hs.1.trans hv.1) hv.2 ht.2 h)))
        positivity)
    exact hslevel.trans (by linarith only [h,hi])

end Obukhov
