import Obukhov.Valley
import Obukhov.ExposureContinuation
import Obukhov.KZ

open Set Filter
open scoped Topology
noncomputable section
namespace Obukhov.Astra

def Extends (μ T : ℝ) (Z : ℝ → L2) : Prop :=
  ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
    ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t

/-- Local existence, uniqueness, and an extension theorem on half-open intervals
suffice for a single solution on all forward times. -/
theorem patch {μ : ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ 1) (Z0 : L2)
    (he : ∀ T : ℝ, 0 < T → ∀ Z, IsPreterminalSolution μ T Z → Extends μ T Z) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t := by
  let Good := fun d (Y : ℝ → L2) => Y 0 = Z0 ∧
    ∀ t ∈ Icc 0 d, HasDerivWithinAt Y (F μ (Y t)) (Icc 0 d) t
  let D := {d : ℝ | ∃ Y, Good d Y}
  obtain ⟨l,hl,V,hV0,hV⟩ := valley_local_solution hμ hm Z0
  have hlD : l ∈ D := ⟨V,hV0,hV⟩
  have hchoice (t : ℝ) : ∃ Y, t ∈ D → Good t Y := by
    by_cases ht : t ∈ D
    · obtain ⟨Y,hY⟩ := ht
      exact ⟨Y,fun _ => hY⟩
    · exact ⟨V,fun h => (ht h).elim⟩
  choose S hS using hchoice
  let Z := fun t => S t t
  have agree (d : ℝ) (hd : d ∈ D) : EqOn Z (S d) (Icc 0 d) := by
    intro t ht
    have hs : Good t (S d) :=
      ⟨(hS d hd).1,fun u hu => ((hS d hd).2 u (Icc_subset_Icc_right ht.2 hu)).mono
        (Icc_subset_Icc_right ht.2)⟩
    have htD : t ∈ D := ⟨S d,hs⟩
    exact unique hμ hm (hS t htD).2 hs.2 ((hS t htD).1.trans hs.1.symm) (right_mem_Icc.mpr ht.1)
  have h0 : Z 0 = Z0 := (agree l hlD (left_mem_Icc.mpr hl.le)).trans (hS l hlD).1
  have hlocal (t : ℝ) (ht : 0 ≤ t) (d : ℝ) (hd : d ∈ D) (htd : t < d) :
      HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t := by
    have ht' : t ∈ Icc 0 d := ⟨ht,htd.le⟩
    have hh : HasDerivWithinAt Z (F μ (S d t)) (Icc 0 d) t :=
      ((hS d hd).2 t ht').congr (fun _ hu => agree d hd hu) (agree d hd ht')
    rw [← agree d hd ht'] at hh
    exact hh.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Iio d,isOpen_Iio,htd,fun _ hs => ⟨hs.2,hs.1.le⟩⟩)
  have hub : ¬ BddAbove D := by
    intro hD
    let T := sSup D
    have hT : 0 < T := hl.trans_le (le_csSup hD hlD)
    have hz : IsPreterminalSolution μ T Z := by
      intro t ht
      obtain ⟨d,hd,htd⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨l,hlD⟩) ht.2
      exact (hlocal t ht.1 d hd htd).mono Ico_subset_Ici_self
    obtain ⟨U,hU,W,hW,hW'⟩ := he T hT Z hz
    have hu : U ∈ D := ⟨W,(hW (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT⟩)).trans h0,hW'⟩
    exact hU.not_ge (le_csSup hD hu)
  refine ⟨Z,h0,fun t ht => ?_⟩
  obtain ⟨d,hd,htd⟩ := not_bddAbove_iff.mp hub t
  exact hlocal t ht d hd htd

end Obukhov.Astra
