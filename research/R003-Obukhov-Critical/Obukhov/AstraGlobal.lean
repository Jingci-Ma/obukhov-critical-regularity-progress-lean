import Obukhov.AstraPhysical
import Obukhov.ExactConeMaxima
import Obukhov.NoDefectTraceContinuation

open Set Filter MeasureTheory
open scoped Real Topology InnerProductSpace
noncomputable section
namespace Obukhov.Astra

variable {μ T : ℝ} {Z : ℝ → L2}

theorem actual_compact (hZ : IsPreterminalSolution μ T Z) : CompactTail T Z := by
  intro a ha ε hε
  have hc : ContinuousOn Z (Icc 0 a) := fun t ht =>
    (restrict hZ le_rfl ha.2 t ht).continuousWithinAt
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail hc (sq_pos_of_pos hε)
  filter_upwards [eventually_ge_atTop J] with k hk
  intro t ht
  have hs : Summable (fun n : ℕ => (Z t (k+2+n))^2) := by
    simpa [Nat.add_comm (k+2)] using (summable_nat_add_iff (k+2)).2 (summable_sq (Z t))
  have h : (X Z k t)^2 < ε^2 := by
    rw [X,neg_sq]
    exact (hs.le_tsum 0 (fun _ _ => by positivity)).trans_lt
      (hJ (k+2) (by omega) t ht)
  exact lt_of_not_ge fun hge => h.not_ge (pow_le_pow_left₀ hε.le hge 2)

def E (μ : ℝ) (Z : ℝ → L2) (k : ℕ) (t : ℝ) : ℝ := frozenTailEnergy μ (k+2) (Z t)

/-- The only endpoint compactness input for this law is in physical variables. -/
theorem actual_suffix (hμ : 0 < μ) (hm : μ < 1) (hT : 0 < T)
    (hZ : IsPreterminalSolution μ T Z) : SuffixLaw μ T Z (E μ Z) := by
  constructor
  · intro k t
    rw [E,E,X,neg_sq]
    exact frozenTailEnergy_peel hμ.le hm.le _ _
  · intro k t
    exact tsum_nonneg (fun n => mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))
  · intro k
    unfold E
    simp_rw [normalizedTail_eq_inner hμ.le hm.le]
    have hc : ContinuousOn Z (Ico 0 T) := fun t ht => (hZ t ht).continuousWithinAt
    exact ((wmul _ _).continuous.comp_continuousOn hc).inner hc
  · intro k t ht
    have hd := frozenTailEnergy_hasDerivAt hμ.le hm.le hZ ht (k+2)
    convert hd using 1
    rw [X,X,neg_sq]
    ring
  · exact fun k t hc => cold_energy hμ hm k t hc
  · intro ε hε
    obtain ⟨W,hw,_⟩ := exists_strong_physical_terminal_trace hμ hm hT hZ
    obtain ⟨V,hc,hv⟩ := physical_closure hm.le hZ hw
    obtain ⟨J,hJ⟩ := proper_uniform_square_tail hc hε
    filter_upwards [eventually_ge_atTop J] with k hk
    intro t ht
    rw [E,scaled_tail_eq hμ.le hm.le,← hv t ht]
    exact hJ (k+2) (by omega) t (Ico_subset_Icc_self ht)

/-- Continuation for every half-open critical solution, with no sign or decay
hypothesis beyond membership in the critical Hilbert space. -/
theorem extend_critical (hμ : 0 < μ) (hm : μ < 1) (hT : 0 < T)
    (hZ : IsPreterminalSolution μ T Z) : Extends μ T Z := by
  by_contra hn
  have hc := actual_compact hZ
  exact no_cascade hμ hm hT hZ (actual_suffix hμ hm hT hZ) hc
    (actual_records hμ hm.le hT hZ hn hc) (high_shells hμ hm.le hT hZ hn zero_lt_one)

/-- Global existence in the rescaled critical space. -/
theorem global_critical (hμ : 0 < μ) (hm : μ < 1) (Z0 : L2) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t :=
  patch hμ.le hm.le Z0 (fun _ ht _ hz => extend_critical hμ hm ht hz)

/-- Existence and uniqueness on the forward half-line. -/
theorem wellposed_critical (hμ : 0 < μ) (hm : μ < 1) (Z0 : L2) :
    ∃ Z : ℝ → L2, Z 0 = Z0 ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt Z (F μ (Z t)) (Ici 0) t) ∧
      ∀ Y : ℝ → L2, Y 0 = Z0 →
        (∀ t, 0 ≤ t → HasDerivWithinAt Y (F μ (Y t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → Y t = Z t := by
  obtain ⟨Z,h0,hz⟩ := global_critical hμ hm Z0
  exact ⟨Z,h0,hz,fun _ hy h => global_unique hμ.le hm.le h hz (hy.trans h0.symm)⟩

end Obukhov.Astra
