import Obukhov.MacroscopicFrontFirstHit
import Obukhov.MacroscopicFrontUpper

open Filter Set
open scoped Topology
noncomputable section
namespace Obukhov

/-- If terminal physical energy is lost, the first crossing of every
fixed macroscopic physical level has a two-sided geometric time scale.
This does not control the earlier, subphysical exposure front. -/
theorem eventual_macroscopic_front_geometric_clock {μ T level : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hlevel0 : 0 < level)
    (hlevel : level < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2)
    {a : ℝ} (ha0 : 0 < a) (har : Real.sqrt μ < a^2) (ha1 : a^2 < 1) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
    let D := M^2-‖W‖^2
    ∀ᶠ k : ℕ in atTop, ∃ s ∈ Ioo 0 T,
      μ^(k+3)*frozenTailEnergy μ (k+3) (Z s) = level ∧
      (∀ t ∈ Ico 0 s, μ^(k+3)*frozenTailEnergy μ (k+3) (Z t) < level) ∧
      r^(k+2)*(D-level) ≤ 2*M^3*(T-s) ∧
      r*(T-s)*level^2 ≤ 2*r^(k+3)*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹ := by
  intro r M D
  apply (eventually_physical_suffix_first_hit hμ0 hμ1.le hT hZ hW hlevel0 hlevel).mono
  intro k hk
  obtain ⟨s,hs,hsL,hfirst⟩ := hk
  have hs' : s ∈ Ico 0 T := ⟨hs.1.le,hs.2⟩
  refine ⟨s,hs,hsL,hfirst,?_,?_⟩
  · have hh := physical_defect_remaining_time_lower hμ0 hμ1.le hT hZ hW hs' (k+2)
    dsimp only at hh
    rw [hsL] at hh
    exact hh
  · exact physical_defect_remaining_time_upper hμ0 hμ1 hT hZ hW
      hlevel0.le hlevel.le hs' k hsL.ge ha0 har ha1

end Obukhov
