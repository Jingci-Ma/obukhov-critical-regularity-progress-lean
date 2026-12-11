import Obukhov.NoDefectTraceContinuation
import Obukhov.Barrier

open Filter Set MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

/-- A uniformly nonpositive high-shell suffix throughout a terminal
interval prevents finite-time breakdown. No decay-rate or bounded
terminal-trace assumption is made. -/
theorem extend_of_permanently_nonpositive_suffix {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (N : ℕ) (hneg : ∀ t ∈ Ico s T, ∀ j ≥ N, Z t j ≤ 0) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  have hCont : ContinuousOn Z (Icc 0 s) := fun u hu =>
    ((hZ u ⟨hu.1,hu.2.trans_lt hs.2⟩).mono
      (show Icc 0 s ⊆ Ico 0 T from fun _ hv => ⟨hv.1,hv.2.trans_lt hs.2⟩)).continuousWithinAt
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let M := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let K : ℝ := 6/(μ*(1-μ))
  let K₀ := max K (max (T^2*M^2/μ^(N+3)) (T^2*E^2))
  have hK : 0 ≤ K := div_nonneg (by norm_num) (mul_nonneg hμ.le (sub_nonneg.mpr hμ1.le))
  refine extend_of_proper_cone_feedback (s := 0) (K₀ := K₀) hμ hμ1
    ⟨le_rfl,hs.1.trans_lt hs.2⟩ hK hZ ?_
  intro S hS t ht j
  have hc : ContinuousOn Z (Icc 0 S) := fun u hu => ((hZ u ⟨hu.1,hu.2.trans_lt hS.2⟩).mono
    (show Icc 0 S ⊆ Ico 0 T from fun _ hv => ⟨hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
  obtain ⟨_,hSup⟩ := proper_cone_sup_controls hμ.le hμ1.le hS.1 hc
  let C := max 1 (properConeSup μ 0 S Z)
  have hC : 1 ≤ C := le_max_left _ _
  have hB (u : ℝ) (hu : u ∈ Ico 0 S) (k : ℕ) :
      defectTail μ Z u k ≤ C*((Real.sqrt μ)^k/(S-u))^2 :=
    (physical_tail_le_cone_iff hμ hu.2 (Z u) k).2
      ((hSup u hu k).trans (le_max_right _ _))
  by_cases hsj : s ≤ t ∧ N+3 ≤ j
  · have hsign (l : ℕ) (hl : j-2 ≤ l) (u : ℝ) (hu : u ∈ Icc t ((t+S)/2)) :
        Z u l ≤ 0 :=
      hneg u ⟨hsj.1.trans hu.1, hu.2.trans_lt (by linarith only [ht.2,hS.2])⟩ l
        (by have := hsj.2; omega)
    have hstep := defect_cold_midpoint_improves hμ hμ1 hZ ht.1 ht.2 hS.2 hC hB j
      (by have := hsj.2; omega) hsign
    have hbound : properConeTail μ S Z t j ≤ K*C^(3/4:ℝ) :=
      (physical_tail_le_cone_iff hμ ht.2 (Z t) j).1 (by
        rw [← sqrt_mul_sqrt_sqrt_eq_three_quarter (zero_le_one.trans hC)]
        exact hstep)
    by_cases hSup1 : 1 ≤ properConeSup μ 0 S Z
    · rw [show C = properConeSup μ 0 S Z from max_eq_right hSup1] at hbound
      exact hbound.trans (le_max_right _ _)
    · rw [show C = 1 from max_eq_left (le_of_not_ge hSup1), Real.one_rpow, mul_one] at hbound
      exact hbound.trans ((le_max_left _ _).trans (le_max_left _ _))
  · by_cases htime : s ≤ t
    · have hj : j < N+3 := lt_of_not_ge (fun hh => hsj ⟨htime,hh⟩)
      have hBcap : μ^j*frozenTailEnergy μ j (Z t) ≤ M^2 := by
        have hh := frozenTailEnergy_physical_remainder hμ.le hμ1.le j (Z t)
        rw [terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨ht.1,ht.2.trans hS.2⟩] at hh
        exact hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun n _ =>
          mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))))
      have hjpow := pow_le_pow_of_le_one hμ.le hμ1.le hj.le
      have htail : frozenTailEnergy μ j (Z t) ≤ M^2/μ^(N+3) := by
        apply (le_div_iff₀ (pow_pos hμ _)).2
        have hnon : 0 ≤ frozenTailEnergy μ j (Z t) := tsum_nonneg fun _ => by positivity
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hjpow hnon).trans hBcap
      have hage : (S-t)^2 ≤ T^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (by linarith [hS.2,ht.1]) 2
      have htail0 : 0 ≤ frozenTailEnergy μ j (Z t) := tsum_nonneg fun _ => by positivity
      change (S-t)^2*frozenTailEnergy μ j (Z t) ≤ _
      have hb := mul_le_mul hage htail htail0 (sq_nonneg T)
      exact (hb.trans_eq (by ring)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    · have hst : t ≤ s := (lt_of_not_ge htime).le
      have htail : frozenTailEnergy μ j (Z t) ≤ ‖Z t‖^2 := by
        refine (frozenTailEnergy_le_critical_tail hμ.le hμ1.le j (Z t)).trans ?_
        rw [norm_sq_eq_tsum]
        have he := (summable_sq (Z t)).sum_add_tsum_nat_add j
        simp_rw [Nat.add_comm _ j] at he
        linarith only [he, Finset.sum_nonneg (fun k (_ : k ∈ Finset.range j) =>
          sq_nonneg (Z t k))]
      have htail' := htail.trans (pow_le_pow_left₀ (norm_nonneg _) (hE t ⟨ht.1,hst⟩) 2)
      have hage : (S-t)^2 ≤ T^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (by linarith [hS.2,ht.1]) 2
      have htail0 : 0 ≤ frozenTailEnergy μ j (Z t) := tsum_nonneg fun _ => by positivity
      change (S-t)^2*frozenTailEnergy μ j (Z t) ≤ _
      exact (mul_le_mul hage htail' htail0 (sq_nonneg T)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))


/-- Strict positivity at a proper time survives in the finite terminal
trace, because the fixed predecessor is bounded up to the endpoint. -/
theorem terminal_coordinate_pos_of_proper_pos {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (k : ℕ) {A : ℝ}
    (hLim : Tendsto (fun t => Z t (k+2)) (𝓝[Ico 0 T] T) (𝓝 A))
    {u : ℝ} (hu : u ∈ Ico 0 T) (hpos : 0 < Z u (k+2)) : 0 < A := by
  let r := Real.sqrt μ
  let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖/(r^(k+1))
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hM : 0 ≤ M := div_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hsing (t : ℝ) (ht : t ∈ Ico 0 T) : Z t (k+1) ≤ M := by
    have hc := abs_apply_le (terminalPhysicalScale μ hμ1 (Z t)) (k+1)
    rw [terminalPhysicalScale_apply, abs_mul, abs_of_nonneg (pow_nonneg hr.le _),
      terminalPhysicalScale_norm_conserved hμ.le hμ1 hZ ht] at hc
    refine (le_abs_self _).trans ((le_div_iff₀ (pow_pos hr _)).2 ?_)
    rwa [mul_comm]
  let B := Z u (k+2)*Real.exp (-((T-u)*M))
  have hB : 0 < B := mul_pos hpos (Real.exp_pos _)
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hfilter : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico u T := by
    rw [nhdsWithin_Ico_eq_nhdsLT hT, ←nhdsWithin_Ico_eq_nhdsLT hu.2]
    exact eventually_mem_nhdsWithin
  apply hB.trans_le
  apply ge_of_tendsto hLim
  apply hfilter.mono
  intro t ht
  have hd (s : ℝ) (hs : s ∈ Icc u t) : HasDerivWithinAt Z (F μ (Z s)) (Icc u t) s :=
    (hZ s ⟨hu.1.trans hs.1,hs.2.trans_lt ht.2⟩).mono
      (show Icc u t ⊆ Ico 0 T from fun _ hv => ⟨hu.1.trans hv.1,hv.2.trans_lt ht.2⟩)
  have hZc : ContinuousOn Z (Icc u t) := fun s hs => (hd s hs).continuousWithinAt
  have hc : ContinuousOn (fun s => -(Z s (k+1))) (Icc u t) :=
    ((coord (k+1)).continuous.comp_continuousOn hZc).neg
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (continuous_const.intervalIntegrable u t : IntervalIntegrable (fun _ => -M) volume u t)
    (hc.intervalIntegrable_of_Icc ht.1)
    (fun s hs => neg_le_neg (hsing s ⟨hu.1.trans hs.1,hs.2.trans_lt ht.2⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hlow : -((T-u)*M) ≤ ∫ s in u..t, -(Z s (k+1)) := by
    have hA := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2.le u) hM
    linarith only [hi,hA]
  have hB' : B ≤ Z u (k+2)*Real.exp (∫ s in u..t, -(Z s (k+1))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlow) hpos.le
  have hh := ahead_le hμ.le ht.1 hd k
  exact hB'.trans (by linarith only [hh])

/-- Nonpositive terminal values on every sufficiently remote shell
already imply continuation, even with no bound on their magnitude. -/
theorem extend_of_eventually_nonpositive_terminal_trace {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (v : ℕ → ℝ) (hCoord : ∀ j, Tendsto (fun t => Z t j) (𝓝[Ico 0 T] T) (𝓝 (v j)))
    (hneg : ∃ N, ∀ j ≥ N, v j ≤ 0) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  obtain ⟨N,hN⟩ := hneg
  apply extend_of_permanently_nonpositive_suffix hμ hμ1 (s := 0) ⟨le_rfl,hT⟩ hZ (N+2)
  intro u hu j hj
  by_contra! hpos
  let k := j-2
  have hk : k+2 = j := by dsimp [k]; omega
  have hh : 0 < v (k+2) := terminal_coordinate_pos_of_proper_pos hμ hμ1.le hT hZ k
    (hCoord (k+2)) hu (by rwa [hk])
  rw [hk] at hh
  exact (not_lt_of_ge (hN j (by omega))) hh


/-- Cofinal nonnegative shells at any proper time give continuation, even
if the original time origin did not have those signs. -/
theorem extend_of_cofinal_nonnegative_at_proper_time {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hs : s ∈ Ico 0 T)
    (hco : ∀ N : ℕ, ∃ j ≥ N, 0 ≤ Z s j) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  obtain ⟨V,hV0,hV⟩ := barrier_global hμ hμ1 (Z s) hco
  have hVc : ContinuousOn V (Icc 0 (T-s)) := fun t ht =>
    ((hV t ht.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hZc : ContinuousOn Z (Icc 0 s) := fun t ht =>
    ((hZ t ⟨ht.1,ht.2.trans_lt hs.2⟩).mono
      (show Icc 0 s ⊆ Ico 0 T from fun _ hv => ⟨hv.1,hv.2.trans_lt hs.2⟩)).continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc
  apply extend_of_preterminal_norm_bound hμ.le hμ1 (hs.1.trans_lt hs.2) hZ (M := max A B)
  intro t ht
  rcases le_or_gt t s with hts | hts
  · exact (hA t ⟨ht.1,hts⟩).trans (le_max_left _ _)
  · let Y := fun u => Z (s+u)
    have hMap : MapsTo (fun u : ℝ => s+u) (Icc 0 (t-s)) (Ico 0 T) := by
      intro u hu
      exact ⟨by linarith [hs.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hY (u : ℝ) (hu : u ∈ Icc 0 (t-s)) :
        HasDerivWithinAt Y (F μ (Y u)) (Icc 0 (t-s)) u := by
      have hh := (hZ (s+u) (hMap hu)).scomp u
        ((hasDerivWithinAt_id u (Icc 0 (t-s))).const_add s) hMap
      simpa only [Y, Function.comp_def, one_smul] using hh
    have hu : t-s ∈ Icc 0 (t-s) := ⟨sub_nonneg.mpr hts.le,le_rfl⟩
    have h0 : Y 0 = V 0 := by simp [Y,hV0]
    have hEq := unique hμ.le hμ1 hY (fun u hu => (hV u hu.1).mono Icc_subset_Ici_self) h0 hu
    have he : Z t = V (t-s) := by
      simpa only [Y,add_sub_cancel] using hEq
    exact (congrArg norm he).le.trans ((hB _ ⟨hu.1,sub_le_sub_right ht.2.le _⟩).trans (le_max_right _ _))

/-- The remaining breakdown scenario has both unbounded terminal
coordinates and arbitrarily remote sign changes arbitrarily late. -/
theorem terminal_trace_and_sign_flip_obstruction {μ T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∃ v : ℕ → ℝ,
      (∀ j, Tendsto (fun t => Z t j) (𝓝[Ico 0 T] T) (𝓝 (v j))) ∧
      (∀ M : ℝ, ∃ j, M < |v j|) ∧
      ∀ s ∈ Ico 0 T, ∀ N : ℕ, ∃ j ≥ N, ∃ t ∈ Ioo s T,
        Z s j < 0 ∧ 0 < Z t j := by
  obtain ⟨v,hv⟩ := exists_terminal_coordinate_trace hμ hμ1.le hZ
  refine ⟨v,hv,?_,?_⟩
  · intro M
    by_contra! hM
    exact hNo (extend_of_bounded_terminal_trace hμ hμ1 hT hZ v ⟨M,hM⟩ hv)
  · intro s hs N
    have hneg : ∃ K : ℕ, ∀ j ≥ K, Z s j < 0 := by
      by_contra! hc
      exact hNo (extend_of_cofinal_nonnegative_at_proper_time hμ hμ1.le hZ hs hc)
    have hpos : ∀ K : ℕ, ∃ j ≥ K, 0 < v j := by
      by_contra! hK
      exact hNo (extend_of_eventually_nonpositive_terminal_trace hμ hμ1 hT hZ v hv hK)
    obtain ⟨K,hK⟩ := hneg
    obtain ⟨j,hj,hjpos⟩ := hpos (max K N)
    haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
    have he : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ioo s T := by
      rw [nhdsWithin_Ico_eq_nhdsLT hT, ←nhdsWithin_Ioo_eq_nhdsLT hs.2]
      exact eventually_mem_nhdsWithin
    obtain ⟨t,ht,htpos⟩ := (he.and ((hv j).eventually (Ioi_mem_nhds hjpos))).exists
    exact ⟨j,(le_max_right _ _).trans hj,t,ht,hK j ((le_max_left _ _).trans hj),htpos⟩

end Obukhov
