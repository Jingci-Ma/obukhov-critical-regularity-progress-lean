import Obukhov.DefectColdStep
import Obukhov.DefectColdCone
import Obukhov.ConeSupBootstrap
import Obukhov.BoundedTerminalContinuation

open Filter Set
open scoped Real Topology
noncomputable section
namespace Obukhov

private lemma sqrt_mul_sqrt_sqrt_eq_rpow {C : ℝ} (hC : 0 < C) :
    Real.sqrt C * Real.sqrt (Real.sqrt C) = C^(3/4:ℝ) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hC.le, ← Real.rpow_add hC]
  congr 1
  norm_num

set_option maxHeartbeats 1800000 in
/-- Under a strictly positive physical defect, every shortened horizon
would obey a common normalized-tail bound; Type-I exclusion would then
extend through the supposed defective endpoint. -/
theorem extend_of_hypothetical_physical_defect {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j)))
    (hD : 0 < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2) :
    ∃ S > T, ∃ U : ℝ → L2, EqOn U Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt U (F μ (U t)) (Icc 0 S) t := by
  obtain ⟨ε,hε,hcone⟩ := exists_defect_cold_cone hμ hμ1 hT hZ hW hD
  let r := Real.sqrt μ
  let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let δ := min (ε*r^2) (r^3/(2*T))
  let K : ℝ := 6/(μ*(1-μ))
  let K₀ := max K (M^2/δ^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r ≤ 1 := by dsimp [r]; simpa using (Real.sqrt_le_sqrt hμ1.le)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hK : 0 ≤ K := div_nonneg (by norm_num) (mul_nonneg hμ.le (sub_nonneg.mpr hμ1.le))
  refine extend_of_proper_cone_feedback (s := 0) (K₀ := K₀) hμ hμ1 ⟨le_rfl,hT⟩ hK hZ ?_
  intro S hS t ht j
  have hc : ContinuousOn Z (Icc 0 S) := fun u hu => ((hZ u ⟨hu.1,hu.2.trans_lt hS.2⟩).mono
    (show Icc 0 S ⊆ Ico 0 T from fun _ hv => ⟨hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
  obtain ⟨hSup0,hSup⟩ := proper_cone_sup_controls hμ.le hμ1.le hS.1 hc
  let C := max 1 (properConeSup μ 0 S Z)
  have hC : 1 ≤ C := le_max_left _ _
  have hB (u : ℝ) (hu : u ∈ Ico 0 S) (k : ℕ) :
      defectTail μ Z u k ≤ C*((Real.sqrt μ)^k/(S-u))^2 :=
    (physical_tail_le_cone_iff hμ hu.2 (Z u) k).2
      ((hSup u hu k).trans (le_max_right _ _))
  have hA : 0 < S-t := sub_pos.mpr ht.2
  by_cases hsmall : r^j ≤ δ*(S-t)
  · have hj : 4 ≤ j := by
      by_contra! hn
      have hpow := pow_le_pow_of_le_one hr.le hr1 (show j ≤ 3 by omega)
      have hTage : S-t < 2*T := by linarith only [hS.2,ht.1,hT]
      have hδ' : δ ≤ r^3/(2*T) := min_le_right _ _
      have hval : r^3 < r^3 := calc
        _ ≤ r^j := hpow
        _ ≤ δ*(S-t) := hsmall
        _ ≤ (r^3/(2*T))*(S-t) := mul_le_mul_of_nonneg_right hδ' hA.le
        _ < (r^3/(2*T))*(2*T) :=
          mul_lt_mul_of_pos_left hTage (by positivity)
        _ = _ := by field_simp [hT.ne']
      exact (lt_irrefl _ hval)
    have hjpow : r^(j-2)*r^2 = r^j := by
      rw [←pow_add, Nat.sub_add_cancel (show 2≤j by omega)]
    have hsign (l : ℕ) (hl : j-2 ≤ l) (u : ℝ) (hu : u ∈ Icc t ((t+S)/2)) :
        Z u l ≤ 0 := by
      have hg : r^(j-2) ≤ ε*(T-t) := by
        apply le_of_mul_le_mul_right ?_ (sq_pos_of_pos hr)
        rw [hjpow]
        have h₁ : δ*(S-t) ≤ (ε*r^2)*(S-t) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hA.le
        have h₂ : (ε*r^2)*(S-t) ≤ (ε*r^2)*(T-t) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hS.2.le _) (by positivity)
        exact hsmall.trans (h₁.trans (h₂.trans_eq (by ring)))
      exact (hcone (j-2) (by omega) t ⟨ht.1,ht.2.trans hS.2⟩ hg l hl u
        ⟨ht.1.trans hu.1,by linarith only [hu.2,hS.2]⟩).le
    have hstep := defect_cold_midpoint_improves hμ hμ1 hZ ht.1 ht.2 hS.2 hC hB j
      (by omega) hsign
    have hpow_eq := sqrt_mul_sqrt_sqrt_eq_rpow (zero_lt_one.trans_le hC)
    rw [hpow_eq] at hstep
    have hstep' : properConeTail μ S Z t j ≤ K*C^(3/4:ℝ) :=
      (physical_tail_le_cone_iff hμ ht.2 (Z t) j).1 hstep
    by_cases hSup1 : 1 ≤ properConeSup μ 0 S Z
    · rw [show C = properConeSup μ 0 S Z from max_eq_right hSup1] at hstep'
      exact hstep'.trans (le_max_right _ _)
    · rw [show C = 1 from max_eq_left (le_of_not_ge hSup1), Real.one_rpow, mul_one] at hstep'
      exact hstep'.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hratio : δ ≤ r^j/(S-t) := (le_div_iff₀ hA).2 (le_of_not_ge hsmall)
    have hBcap : defectTail μ Z t j ≤ M^2 := by
      have hh := frozenTailEnergy_physical_remainder hμ.le hμ1.le j (Z t)
      rw [terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨ht.1,ht.2.trans hS.2⟩] at hh
      exact hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun n _ =>
        mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))))
    have hs : M^2 ≤ (M^2/δ^2)*(r^j/(S-t))^2 := by
      have hsq := pow_le_pow_left₀ hδ.le hratio 2
      have hm := mul_le_mul_of_nonneg_left hsq (div_nonneg (sq_nonneg M) (sq_nonneg δ))
      refine le_trans ?_ hm
      field_simp [hδ.ne']
      exact le_rfl

    have hh := (physical_tail_le_cone_iff hμ ht.2 (Z t) j).1 (hBcap.trans hs)
    exact hh.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- A critical preterminal trajectory has no finite-terminal loss of
physical energy. It may still have an unbounded unweighted trace, so
this is not an arbitrary-data global regularity theorem. -/
theorem no_physical_terminal_defect {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ j, Tendsto (fun t => terminalPhysicalScale μ hμ1.le (Z t) j)
      (𝓝[Ico 0 T] T) (𝓝 (W j))) :
    ‖W‖ = ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ := by
  let J := 𝓝[Ico 0 T] T
  haveI : J.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ t : ℝ in J, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  have hle : ‖W‖ ≤ ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ :=
    lp.norm_le_of_tendsto
      (he.mono (fun _ ht => (terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ht).le))
      (tendsto_pi_nhds.2 hW)
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  have hD : 0 < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖^2 - ‖W‖^2 := by
    have hsum : 0 < ‖terminalPhysicalScale μ hμ1.le (Z 0)‖ + ‖W‖ :=
      add_pos_of_pos_of_nonneg ((norm_nonneg _).trans_lt hlt) (norm_nonneg _)
    nlinarith only [mul_pos (sub_pos.mpr hlt) hsum]
  obtain ⟨S,hS,U,hUZ,hU⟩ := extend_of_hypothetical_physical_defect hμ hμ1 hT hZ hW hD
  have hUPre : IsPreterminalSolution μ S U := fun t ht =>
    (hU t ⟨ht.1,ht.2.le⟩).mono Ico_subset_Icc_self
  have hUt : Tendsto (fun t => terminalPhysicalScale μ hμ1.le (U t)) J
      (𝓝 (terminalPhysicalScale μ hμ1.le (U T))) := by
    have hUc := (hU T ⟨hT.le,hS.le⟩).continuousWithinAt.mono
      (show Ico 0 T ⊆ Icc 0 S from fun _ ht => ⟨ht.1,ht.2.le.trans hS.le⟩)
    exact (terminalPhysicalScale μ hμ1.le).continuous.continuousAt.tendsto.comp hUc
  have hEq : W = terminalPhysicalScale μ hμ1.le (U T) := by
    ext j
    apply tendsto_nhds_unique (hW j)
    refine ((coord j).continuous.continuousAt.tendsto.comp hUt).congr' ?_
    exact he.mono fun t ht => by
      change terminalPhysicalScale μ hμ1.le (U t) j = terminalPhysicalScale μ hμ1.le (Z t) j
      rw [hUZ ht]
  apply hne
  rw [hEq, terminalPhysicalScale_norm_conserved hμ.le hμ1.le hUPre ⟨hT.le,hS⟩]
  rw [hUZ ⟨le_rfl,hT⟩]

end Obukhov
