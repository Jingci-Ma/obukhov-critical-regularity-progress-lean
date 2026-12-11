import Obukhov.MacroscopicFrontClock
import Obukhov.PhysicalExposureTime

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

/-- After a macroscopic crossing at shell i, the fourth power of the
remaining exposure on a shell j to its right grows at most like
r^(-3 (j-i)). This is the quantitative separation between the physical
energy front and the much earlier subphysical exposure front. -/
theorem exposure_after_macroscopic_level_fourth {μ T level : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hlevel0 : 0 < level)
    (hlevel : level ≤ ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico s T) (i j : ℕ) (hij : i ≤ j)
    (hslevel : level ≤ μ^(i+3)*frozenTailEnergy μ (i+3) (Z s))
    {a : ℝ} (ha0 : 0 < a) (har : Real.sqrt μ < a^2) (ha1 : a^2 < 1) :
    let r := Real.sqrt μ
    let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
    let C := M^3*(5+r)/r
    let G := 2*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹/(r*level^2)
    ((∫ u in s..t, negPart (Z u) (j+3))*r^(j-i))^4 ≤
      G^3*C*r^(j-i) := by
  intro r M C G
  have hr : 0 < r := Real.sqrt_pos.mpr hμ0
  have hM : 0 ≤ M := norm_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd0 : 0 < r*level^2 := mul_pos hr (sq_pos_of_pos hlevel0)
  have h1 := physical_defect_remaining_time_upper hμ0 hμ1 hT hZ hW hlevel0.le hlevel hs i
    hslevel ha0 har ha1
  dsimp only at h1
  have hclock : t-s ≤ G*r^(i+3) := by
    have hw : T-s ≤
        (2*r^(i+3)*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹)/(r*level^2) := by
      apply (le_div_iff₀ hd0).2
      calc
        _ = r*(T-s)*level^2 := by ring
        _ ≤ _ := h1
    have hdiv :
        (2*r^(i+3)*M^3*(5+r)*(1-a^2)⁻¹*(1-r/a^2)⁻¹)/(r*level^2) =
          G*r^(i+3) := by dsimp [G]; ring
    exact (sub_le_sub_right ht.2.le _).trans (hw.trans_eq hdiv)
  have hj := physical_exposure_time_fourth hμ0 hμ1.le hZ hs.1 ht.1 ht.2 j
  change ((∫ u in s..t, negPart (Z u) (j+3))*r^(j+3))^4 ≤ (t-s)^3*C*r^(j+3) at hj
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ht.1) hclock 3
  have hh := hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hC)
    (pow_nonneg hr.le _))
  have er : r^(j+3) = r^(i+3)*r^(j-i) := by rw [← pow_add]; congr 1; omega
  rw [er, show (∫ u in s..t, negPart (Z u) (j+3))*(r^(i+3)*r^(j-i)) =
      ((∫ u in s..t, negPart (Z u) (j+3))*r^(j-i))*r^(i+3) by ring,
    mul_pow, show ((G*r^(i+3))^3*C)*(r^(i+3)*r^(j-i)) =
      (G^3*C*r^(j-i))*(r^(i+3))^4 by ring] at hh
  exact le_of_mul_le_mul_right hh (pow_pos (pow_pos hr _) _)

end Obukhov
