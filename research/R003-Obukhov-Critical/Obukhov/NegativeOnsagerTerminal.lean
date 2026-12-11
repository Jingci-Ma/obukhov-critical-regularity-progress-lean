import Obukhov.PureNegativeTerminalFlux

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

def negativePhysicalCubic (μ : ℝ) (z : L2) (k : ℕ) : ℝ :=
  μ^k*(negPart z k)^3

/-- A one-sided weighted cubic bound for the outward flux. No bound is
needed on any cubic expression involving positive shells. -/
theorem pureNegativePhysicalFlux_le_negativePhysicalCubic {μ : ℝ} (hμ : 0 ≤ μ)
    (z : L2) (k : ℕ) :
    pureNegativePhysicalFlux μ z k ≤
      (2*μ/3)*negativePhysicalCubic μ z k + (4/3)*negativePhysicalCubic μ z (k+1) := by
  let a := negPart z k
  let b := negPart z (k+1)
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have h := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+2*b by positivity)
  have h1 : 2*a*b^2 ≤ (2/3)*a^3+(4/3)*b^3 := by nlinarith only [h]
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hμ (k+1))
  unfold pureNegativePhysicalFlux negativePhysicalCubic
  change 2*μ^(k+1)*a*b^2 ≤ (2*μ/3)*(μ^k*a^3)+(4/3)*(μ^(k+1)*b^3)
  rw [pow_succ μ k] at h2 ⊢
  linarith only [h2]

/-- It suffices that two consecutive integrated negative cubic energies
vanish on a cofinal sequence of shells. No sum across all shells is
assumed. -/
theorem terminal_no_defect_of_cofinal_negative_cubic {μ T : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k)))
    (hC : ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop, ∀ s ∈ Ico 0 T,
      (∫ a in 0..s, negativePhysicalCubic μ (Z a) k) ≤ ε ∧
      (∫ a in 0..s, negativePhysicalCubic μ (Z a) (k+1)) ≤ ε) :
    ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ := by
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2
  obtain ⟨N,hN,hlim⟩ := pureNegative_terminal_flux_recovers_physical_defect hμ0 hμ1 hT hZ hW
  have hnon : 0 ≤ D := by
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun k => ge_of_tendsto (hN k) (he.mono fun s hs =>
      intervalIntegral.integral_nonneg hs.1 (fun _ _ => by unfold pureNegativePhysicalFlux negPart; positivity))
  have hle (ε : ℝ) (hε : 0 < ε) : D ≤ 2*ε := by
    apply le_of_tendsto_of_frequently hlim
    apply (hC ε hε).mono
    intro k hk
    apply le_of_tendsto (hN k)
    apply he.mono
    intro s hs
    have hc : ContinuousOn Z (Icc 0 s) := fun t ht => ((hZ t ⟨ht.1,ht.2.trans_lt hs.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hs.2⟩)).continuousWithinAt
    have hn (j : ℕ) : ContinuousOn (fun t => negPart (Z t) j) (Icc 0 s) := by
      unfold negPart
      have hp : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
      exact hp.comp_continuousOn (((coord j).continuous.comp_continuousOn hc).neg.prodMk continuousOn_const)
    have hf : IntervalIntegrable (fun a => pureNegativePhysicalFlux μ (Z a) k) volume 0 s :=
      ((((continuousOn_const.mul (hn k)).mul ((hn (k+1)).pow 2)) :
        ContinuousOn (fun a => (2*μ^(k+1))*negPart (Z a) k*(negPart (Z a) (k+1))^2)
          (Icc 0 s))).intervalIntegrable_of_Icc hs.1
    have hg (j : ℕ) : IntervalIntegrable (fun a => negativePhysicalCubic μ (Z a) j) volume 0 s :=
      (continuousOn_const.mul ((hn j).pow 3)).intervalIntegrable_of_Icc hs.1
    have hh := intervalIntegral.integral_mono_on hs.1 hf
      (((hg k).const_mul (2*μ/3)).add ((hg (k+1)).const_mul (4/3)))
      (fun t _ => pureNegativePhysicalFlux_le_negativePhysicalCubic hμ0.le (Z t) k)
    rw [intervalIntegral.integral_add ((hg k).const_mul (2*μ/3)) ((hg (k+1)).const_mul (4/3)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
    have hcoef : 0 ≤ 2*μ/3 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hk s hs).1 hcoef
    have h2 := mul_le_mul_of_nonneg_left (hk s hs).2 (show (0:ℝ) ≤ 4/3 by norm_num)
    have h3 : (2*μ/3)*ε ≤ (2/3)*ε :=
      mul_le_mul_of_nonneg_right (by linarith [hμ1.le]) hε.le
    linarith only [hh,h1,h2,h3]
  have h0 : D = 0 := by
    by_contra h
    have hpos : 0 < D := lt_of_le_of_ne hnon (Ne.symm h)
    have hh := hle (D/4) (by positivity)
    linarith
  dsimp [D] at h0
  nlinarith [norm_nonneg W,norm_nonneg (terminalPhysicalScale μ hμ1.le (Z 0))]

end Obukhov
