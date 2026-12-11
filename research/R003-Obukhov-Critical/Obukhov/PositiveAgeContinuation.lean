import Obukhov.PositiveAgeBound
import Obukhov.TerminalPositiveBound
import Obukhov.PermanentNegativeSuffix

open Set Filter MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

/-- Bounded positive exposure on each interval occupying the first three
quarters of the remaining lifespan rules out a critical singularity.
The estimate is uniform over shells; no pointwise positive or negative
amplitude bound and no signs on the terminal trace are assumed. -/
theorem extend_of_positive_age_exposure_bound {μ T s K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) (hK : 0 ≤ K)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hAge : ∀ u ∈ Ico s T, ∀ j : ℕ,
      (∫ t in u..u+3*(T-u)/4, shellPos (Z t) j) ≤ K) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  let A : ℝ := 2*(9+4*K)*Real.exp (2*K)/(μ*(1-μ))
  let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let K₀ := max A (T^2*M^2/μ^3)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.exp_nonneg _))
      (mul_nonneg hμ.le (sub_nonneg.mpr hμ1.le))
  refine extend_of_proper_cone_feedback (K₀ := K₀) hμ hμ1 hs hA hZ ?_
  intro S hS u hu j
  have hZc : ContinuousOn Z (Icc s S) := fun t ht =>
    ((hZ t ⟨hs.1.trans ht.1,ht.2.trans_lt hS.2⟩).mono
      (show Icc s S ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
  obtain ⟨_,hSup⟩ := proper_cone_sup_controls hμ.le hμ1.le hS.1 hZc
  let C := max 1 (properConeSup μ s S Z)
  have hC : 1 ≤ C := le_max_left _ _
  have hB (t : ℝ) (ht : t ∈ Ico u S) (k : ℕ) :
      defectTail μ Z t k ≤ C*((Real.sqrt μ)^k/(S-t))^2 :=
    (physical_tail_le_cone_iff hμ ht.2 (Z t) k).2
      ((hSup t ⟨hu.1.trans ht.1,ht.2⟩ k).trans (le_max_right _ _))
  have huT : u ∈ Ico s T := ⟨hu.1,hu.2.trans hS.2⟩
  have hu0 : 0 ≤ u := hs.1.trans hu.1
  by_cases hj : 4 ≤ j
  · have hb (k : ℕ) : (∫ t in u..u+3*(S-u)/4, shellPos (Z t) k) ≤ K := by
      let b := u+3*(T-u)/4
      have hb0 : u ≤ b := by dsimp [b]; linarith only [huT.2]
      have hbT : b < T := by dsimp [b]; linarith only [huT.2]
      have hc : ContinuousOn Z (Icc u b) := fun t ht =>
        ((hZ t ⟨hu0.trans ht.1,ht.2.trans_lt hbT⟩).mono
          (show Icc u b ⊆ Ico 0 T from fun _ hv => ⟨hu0.trans hv.1,hv.2.trans_lt hbT⟩)).continuousWithinAt
      exact (intervalIntegral.integral_mono_interval (μ := volume) le_rfl
        (by linarith only [hu.2]) (show u+3*(S-u)/4≤b by dsimp [b]; linarith only [hS.2])
        (Eventually.of_forall (fun _ => le_max_right _ _))
        ((continuousOn_shellPos hc k).intervalIntegrable_of_Icc hb0)).trans (hAge u huT k)
    have hh := positive_age_midpoint_improves hμ hμ1 hZ hu0 hu.2 hS.2 hC hK hB hb j hj
    rw [sqrt_mul_sqrt_sqrt_eq_three_quarter (zero_le_one.trans hC)] at hh
    have he : properConeTail μ S Z u j ≤ A*C^(3/4:ℝ) :=
      (physical_tail_le_cone_iff hμ hu.2 (Z u) j).1 hh
    by_cases hSup1 : 1 ≤ properConeSup μ s S Z
    · rw [show C = properConeSup μ s S Z from max_eq_right hSup1] at he
      exact he.trans (le_max_right _ _)
    · rw [show C = 1 from max_eq_left (le_of_not_ge hSup1), Real.one_rpow, mul_one] at he
      exact he.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hcap : μ^j*frozenTailEnergy μ j (Z u) ≤ M^2 := by
      have hh := frozenTailEnergy_physical_remainder hμ.le hμ1.le j (Z u)
      rw [terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨hu0,huT.2⟩] at hh
      exact hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun n _ =>
        mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))))
    have htail0 : 0 ≤ frozenTailEnergy μ j (Z u) := tsum_nonneg fun _ => by positivity
    have he : frozenTailEnergy μ j (Z u) ≤ M^2/μ^3 := by
      apply (le_div_iff₀ (pow_pos hμ _)).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hμ.le hμ1.le (by omega)) htail0).trans hcap
    have ha : (S-u)^2 ≤ T^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hu.2.le) (by linarith only [hS.2,hu0]) 2
    change (S-u)^2*frozenTailEnergy μ j (Z u) ≤ _
    exact ((mul_le_mul ha he htail0 (sq_nonneg T)).trans_eq (by ring)).trans
      ((le_max_right _ _).trans (le_max_left _ _))


/-- An upper bound on the positive parts of the terminal coordinates
alone suffices for continuation; negative terminal coordinates may be
arbitrarily large in absolute value in the hypothesis. -/
theorem extend_of_bounded_positive_terminal_trace {μ T A : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hA : 0 < A)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {v : ℕ → ℝ}
    (hv : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (v k)))
    (hpos : ∀ k, max (v k) 0 ≤ A) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  let δ := Real.log 2/(2*A)
  let s := max 0 (T-δ)
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hs : s ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith only [hδ])⟩
  apply extend_of_positive_age_exposure_bound hμ hμ1 hs (K := T*(2*A)) (by positivity) hZ
  intro u hu j
  let b := u+3*(T-u)/4
  have hub : u ≤ b := by dsimp [b]; linarith only [hu.2]
  have hbT : b < T := by dsimp [b]; linarith only [hu.2]
  have hu0 : 0 ≤ u := hs.1.trans hu.1
  have hc : ContinuousOn Z (Icc u b) := fun t ht =>
    ((hZ t ⟨hu0.trans ht.1,ht.2.trans_lt hbT⟩).mono
      (show Icc u b ⊆ Ico 0 T from fun _ hd => ⟨hu0.trans hd.1,hd.2.trans_lt hbT⟩)).continuousWithinAt
  change (∫ t in u..b, shellPos (Z t) j) ≤ T*(2*A)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hub
    ((continuousOn_shellPos hc j).intervalIntegrable_of_Icc hub) intervalIntegrable_const
    (fun t ht => proper_positive_le_of_bounded_terminal_positive hμ.le hT hA hZ hv hpos j t
      ⟨hu0.trans ht.1,ht.2.trans_lt hbT⟩
      (by have hh := (le_max_right (0:ℝ) (T-δ)).trans (hu.1.trans ht.1)
          linarith only [hh]))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith only [hbT,hu0]) (by positivity))

/-- Every nonextendible critical trajectory must have unbounded
positive shell exposure on arbitrarily late age windows. -/
theorem nonextendible_positive_age_exposure_unbounded {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ u ∈ Ico s T, ∃ j : ℕ,
      K < ∫ t in u..u+3*(T-u)/4, shellPos (Z t) j := by
  by_contra! hh
  exact hNo (extend_of_positive_age_exposure_bound hμ hμ1 hs hK hZ hh)


/-- A Type-I bound on the positive part alone suffices for continuation.
In conjunction with the older negative-part theorem, any singularity
must violate Type I on each sign separately. -/
theorem extend_of_typeI_positive_part {μ T s K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) (hK : 0 ≤ K)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hCap : ∀ t ∈ Ico s T, ∀ j : ℕ, (T-t)*shellPos (Z t) j ≤ K) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  apply extend_of_positive_age_exposure_bound hμ hμ1 hs (K := 3*K) (by positivity) hZ
  intro u hu j
  let b := u+3*(T-u)/4
  let A := T-u
  have hA : 0 < A := sub_pos.mpr hu.2
  have hub : u ≤ b := by dsimp [b]; linarith only [hu.2]
  have hbT : b < T := by dsimp [b]; linarith only [hu.2]
  have hAge : b-u = 3*A/4 := by dsimp [b,A]; ring
  have hu0 : 0 ≤ u := hs.1.trans hu.1
  have hc : ContinuousOn Z (Icc u b) := fun t ht =>
    ((hZ t ⟨hu0.trans ht.1,ht.2.trans_lt hbT⟩).mono
      (show Icc u b ⊆ Ico 0 T from fun _ hv => ⟨hu0.trans hv.1,hv.2.trans_lt hbT⟩)).continuousWithinAt
  have hpoint (t : ℝ) (ht : t ∈ Icc u b) : shellPos (Z t) j ≤ 4*K/A := by
    have hd : A/4 ≤ T-t := by dsimp [A,b] at *; linarith only [ht.2]
    have hp : 0 < A/4 := by positivity
    have h0 : 0 ≤ shellPos (Z t) j := le_max_right _ _
    have he := (mul_le_mul_of_nonneg_right hd h0).trans
      (hCap t ⟨hu.1.trans ht.1,ht.2.trans_lt hbT⟩ j)
    have hpp : shellPos (Z t) j ≤ K/(A/4) := (le_div_iff₀ hp).2 (by rwa [mul_comm])
    exact hpp.trans_eq (by field_simp [hA.ne'])
  have hi := intervalIntegral.integral_mono_on (μ := volume) hub
    ((continuousOn_shellPos hc j).intervalIntegrable_of_Icc hub)
    (continuous_const.intervalIntegrable u b : IntervalIntegrable (fun _ => 4*K/A) volume u b) hpoint
  rw [intervalIntegral.integral_const,smul_eq_mul,hAge] at hi
  refine hi.trans_eq ?_
  field_simp [hA.ne']

/-- Any nonextendible trajectory has unbounded terminal values from
above, not merely unbounded absolute terminal values. -/
theorem nonextendible_terminal_positive_unbounded {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    {v : ℕ → ℝ} (hv : ∀ j, Tendsto (fun t => Z t j) (𝓝[Ico 0 T] T) (𝓝 (v j))) :
    ∀ M : ℝ, ∃ j, M < v j := by
  intro M
  by_contra! hM
  have hA : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  exact hNo (extend_of_bounded_positive_terminal_trace hμ hμ1 hT hA hZ hv
    (fun j => max_le ((hM j).trans (le_max_right _ _)) hA.le))


/-- The unbounded positive exposure must occur arbitrarily far out, in
shells which are still negative at any fixed prescribed proper time. -/
theorem nonextendible_remote_positive_age_exposure {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (K : ℝ) :
    ∃ u ∈ Ico s T, ∃ j ≥ N, Z s j < 0 ∧
      K < ∫ t in u..u+3*(T-u)/4, shellPos (Z t) j := by
  have hneg : ∃ N' : ℕ, ∀ j ≥ N', Z s j < 0 := by
    by_contra! hh
    exact hNo (extend_of_cofinal_nonnegative_at_proper_time hμ hμ1.le hZ hs hh)
  obtain ⟨N',hN'⟩ := hneg
  let L := max N N'
  let r := Real.sqrt μ
  let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖/r^L
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r ≤ 1 := by dsimp [r]; simpa using Real.sqrt_le_sqrt hμ1.le
  have hM : 0 ≤ M := div_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hT : 0 < T := hs.1.trans_lt hs.2
  have hlow (j : ℕ) (hj : j ≤ L) (t : ℝ) (ht : t ∈ Ico 0 T) :
      shellPos (Z t) j ≤ M := by
    have hscaled := abs_apply_le (terminalPhysicalScale μ hμ1.le (Z t)) j
    rw [terminalPhysicalScale_apply,abs_mul,abs_of_nonneg (pow_nonneg hr.le _),
      terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ht] at hscaled
    have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr1 hj) (abs_nonneg _)).trans hscaled
    have hp : |Z t j| ≤ M := (le_div_iff₀ (pow_pos hr L)).2 (by rwa [mul_comm])
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans hp
  let K' := max K (T*M)
  have hK' : 0 ≤ K' := (mul_nonneg hT.le hM).trans (le_max_right _ _)
  obtain ⟨u,hu,j,hj⟩ := nonextendible_positive_age_exposure_unbounded hμ hμ1 hs hZ hNo K' hK'
  have hjL : L ≤ j := by
    by_contra! hh
    let b := u+3*(T-u)/4
    have hb : u ≤ b := by dsimp [b]; linarith only [hu.2]
    have hbT : b < T := by dsimp [b]; linarith only [hu.2]
    have hu0 := hs.1.trans hu.1
    have hc : ContinuousOn Z (Icc u b) := fun t ht =>
      ((hZ t ⟨hu0.trans ht.1,ht.2.trans_lt hbT⟩).mono
        (show Icc u b ⊆ Ico 0 T from fun _ hv => ⟨hu0.trans hv.1,hv.2.trans_lt hbT⟩)).continuousWithinAt
    have hi := intervalIntegral.integral_mono_on (μ := volume) hb
      ((continuousOn_shellPos hc j).intervalIntegrable_of_Icc hb)
      (continuous_const.intervalIntegrable u b : IntervalIntegrable (fun _ => M) volume u b)
      (fun t ht => hlow j hh.le t ⟨hu0.trans ht.1,ht.2.trans_lt hbT⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    exact (not_lt_of_ge (hi.trans ((mul_le_mul_of_nonneg_right
      (by linarith only [hu0,hbT]) hM).trans (le_max_right _ _)))) hj
  exact ⟨u,hu,j,(le_max_left _ _).trans hjL,hN' j ((le_max_right _ _).trans hjL),
    (le_max_left _ _).trans_lt hj⟩

end Obukhov
