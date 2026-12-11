import Obukhov.NegativeAgeContinuation
import Obukhov.ExactConeMaxima

open Set Filter MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

/-- A length-sized lower floor for one physical tail upgrades the
all-sign integral recurrence into a pointwise sublinear feedback. -/
theorem pointwise_tail_of_age_floor {μ T a b t C K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < T) (hC : 1 ≤ C)
    (hB : ∀ u ∈ Icc a b, ∀ j : ℕ,
      defectTail μ Z u j ≤ C*((Real.sqrt μ)^j/(b-a))^2)
    (j : ℕ) (hj : 4 ≤ j)
    (hfloor : ∀ u ∈ Icc a b, Real.exp (-2*K)*defectTail μ Z t j ≤ defectTail μ Z u j) :
    defectTail μ Z t j ≤
      (3*Real.exp (2*K)/(μ*(1-μ)))*(Real.sqrt C*Real.sqrt (Real.sqrt C))*
        ((Real.sqrt μ)^j/(b-a))^2 := by
  let A := b-a
  let Q := 3*(Real.sqrt C * Real.sqrt (Real.sqrt C))/(μ*A)
  have hA : 0 < A := sub_pos.mpr hab
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hI (k : ℕ) (hk : j ≤ k) : (∫ u in a..b, (defectShell μ Z u k)^2) ≤ Q*μ^k :=
    normalized_l2_on_short_window hμ hμ1.le hZ ha hab.le hb hA le_rfl hC hB k (hj.trans hk)
  have hsum := scalar_bound_of_integrated_shells hμ.le hμ1 hZ ha hab.le hb j hfloor hQ hI
  have hden : 0 < A*Real.exp (-2*K) := mul_pos hA (Real.exp_pos _)
  have hh : defectTail μ Z t j ≤ ((1-μ)⁻¹*(Q*μ^j))/(A*Real.exp (-2*K)) := by
    apply (le_div_iff₀ hden).2
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hsum
  convert hh using 1
  have he : μ^j = ((Real.sqrt μ)^j)^2 := by
    rw [←pow_mul,Nat.mul_comm j 2,pow_mul,Real.sq_sqrt hμ.le]
  rw [he, show (-2:ℝ)*K = -(2*K) by ring, Real.exp_neg]
  dsimp only [Q,A]
  field_simp [sub_ne_zero.mpr hab.ne',hμ.ne',ne_of_gt (sub_pos.mpr hμ1),(Real.exp_pos (2*K)).ne']

private theorem backward_floor_of_negExposure {μ T a u K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hu : u < T) (k : ℕ)
    (hcap : ∀ t ∈ Icc a u, (∫ w in t..u, negPart (Z w) k) ≤ K) :
    ∀ t ∈ Icc a u, Real.exp (-2*K)*defectTail μ Z u (k+1) ≤ defectTail μ Z t (k+1) := by
  intro t ht
  have hf := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ (ha.trans ht.1) ht.2 hu k
  have hn : 0 ≤ frozenTailEnergy μ (k+1) (Z t) := tsum_nonneg fun _ => by positivity
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcap t ht) (by norm_num : (0:ℝ) ≤ 2))
  have hm := mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left he hn))
    (Real.exp_nonneg (-2*K))
  have hprod : Real.exp (-2*K)*(frozenTailEnergy μ (k+1) (Z t)*Real.exp (2*K)) =
      frozenTailEnergy μ (k+1) (Z t) := by
    rw [show (-2:ℝ)*K = -(2*K) by ring,mul_left_comm,←Real.exp_add,neg_add_cancel,
      Real.exp_zero,mul_one]
  rw [hprod] at hm
  unfold defectTail
  calc
    _ = μ^(k+1)*(Real.exp (-2*K)*frozenTailEnergy μ (k+1) (Z u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (pow_nonneg hμ.le _)

/-- Near a large normalized cone maximum, neither time direction can
have small predecessor exposure. The two integrals end at the proper,
rather than the terminal, horizon's natural local windows. -/
theorem proper_cone_tail_le_of_local_age_alternative {μ T s S u C K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : 0 ≤ s) (hST : S < T)
    (huS : u < S) (ha : s ≤ u-(S-u))
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ) (hj : 4 ≤ j)
    (hC : 1 ≤ C)
    (hCone : ∀ t ∈ Ico s S, ∀ n, properConeTail μ S Z t n ≤ C)
    (hAge : (∫ t in u-(S-u)..u, negPart (Z t) (j-1)) ≤ K ∨
      (∫ t in u..u+(S-u)/2, shellPos (Z t) (j-1)) ≤ K) :
    properConeTail μ S Z u j ≤
      (12*Real.exp (2*K)/(μ*(1-μ))) * C^(3/4:ℝ) := by
  let r := Real.sqrt μ
  let A := S-u
  let a := u-A
  let b := u+A/2
  let k := j-1
  let J : ℝ := 3*Real.exp (2*K)/(μ*(1-μ))
  have hk : k+1 = j := by dsimp [k]; omega
  have hA : 0 < A := sub_pos.mpr huS
  have hau : a < u := by dsimp [a]; linarith
  have hu0 := hs.trans (ha.trans hau.le)
  have hub : u < b := by dsimp [b]; linarith
  have hbS : b < S := by dsimp [b,A]; linarith
  have hbT := hbS.trans hST
  have huT := huS.trans hST
  have huba : u-a = A := by dsimp [a]; ring
  have hbA : b-u = A/2 := by dsimp [b]; ring
  have hbS' : S-b = A/2 := by dsimp [b,A]; linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hJ : 0 ≤ J := div_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
    (mul_nonneg hμ.le (sub_nonneg.mpr hμ1.le))
  have hw {l v : ℝ} (hl : s ≤ l) (hv : v < S) (hlv : l < v) (hAge : v-l ≤ S-v) :
      ∀ t ∈ Icc l v, ∀ n : ℕ, defectTail μ Z t n ≤ C*(r^n/(v-l))^2 := by
    intro t ht n
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hratio : r^n/(S-t) ≤ r^n/(v-l) :=
      div_le_div_of_nonneg_left (pow_nonneg hr0 _) (sub_pos.mpr hlv)
        (hAge.trans (sub_le_sub_left ht.2 _))
    exact ((physical_tail_le_cone_iff hμ (ht.2.trans_lt hv) (Z t) n).2
      (hCone t ⟨hl.trans ht.1,ht.2.trans_lt hv⟩ n)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (pow_nonneg hr0 _) (sub_nonneg.mpr (ht.2.trans hv.le))) hratio 2) hC0)
  have hbound : defectTail μ Z u j ≤ (4*J)*(Real.sqrt C*Real.sqrt (Real.sqrt C))*(r^j/A)^2 := by
    rcases hAge with hNeg | hPos
    · have ha0 := hs.trans ha
      have hcont : ContinuousOn Z (Icc a u) := fun t ht =>
        ((hZ t ⟨ha0.trans ht.1,ht.2.trans_lt huT⟩).mono
          (show Icc a u ⊆ Ico 0 T from fun _ hv => ⟨ha0.trans hv.1,hv.2.trans_lt huT⟩)).continuousWithinAt
      have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
      have hnc : ContinuousOn (fun t => negPart (Z t) k) (Icc a u) :=
        hmax.comp_continuousOn ((((coord k).continuous.comp_continuousOn hcont).neg).prodMk continuousOn_const)
      have hf := backward_floor_of_negExposure hμ hμ1.le hZ ha0 huT k
        (fun t ht => (intervalIntegral.integral_mono_interval (μ := volume) ht.1
          ht.2 le_rfl (Eventually.of_forall (fun _ => le_max_right _ _))
          (hnc.intervalIntegrable_of_Icc hau.le)).trans hNeg)
      rw [hk] at hf
      have hh := pointwise_tail_of_age_floor hμ hμ1 hZ ha0 hau huT hC
        (hw ha huS hau (by rw [huba])) j hj hf
      rw [huba] at hh
      refine hh.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [hJ]) (by positivity)) (sq_nonneg _)
    · have hcont : ContinuousOn Z (Icc u b) := fun t ht =>
        ((hZ t ⟨hu0.trans ht.1,ht.2.trans_lt hbT⟩).mono
          (show Icc u b ⊆ Ico 0 T from fun _ hv => ⟨hu0.trans hv.1,hv.2.trans_lt hbT⟩)).continuousWithinAt
      have hf (t : ℝ) (ht : t ∈ Icc u b) : Real.exp (-2*K)*defectTail μ Z u (k+1) ≤ defectTail μ Z t (k+1) :=
        physical_suffix_lower_of_positive_exposure hμ hμ1.le hZ hu0 ht.1
          (ht.2.trans_lt hbT) k ((intervalIntegral.integral_mono_interval (μ := volume)
            le_rfl ht.1 ht.2 (Eventually.of_forall (fun _ => le_max_right _ _))
            ((continuousOn_shellPos hcont k).intervalIntegrable_of_Icc hub.le)).trans hPos)
      simp only [hk] at hf
      have hh := pointwise_tail_of_age_floor hμ hμ1 hZ hu0 hub hbT hC
        (hw (ha.trans hau.le) hbS hub (by rw [hbA,hbS'])) j hj hf
      rw [hbA] at hh
      exact hh.trans_eq (by
        dsimp [J,r]
        field_simp [hA.ne',hμ.ne',(sub_pos.mpr hμ1).ne']; ring)
  rw [sqrt_mul_sqrt_sqrt_eq_three_quarter hC0] at hbound
  have hc := (physical_tail_le_cone_iff hμ huS (Z u) j).1 hbound
  convert hc using 1
  dsimp [J]
  ring

/-- A `θ`-near maximizer whose proper cone size is above the explicit
fourth-power cutoff has *both* signed exposures above `K`. For fixed
`θ, μ`, the implied required exposure grows logarithmically in `C`. -/
theorem proper_cone_near_max_forces_local_two_sided_exposure {μ T s S u C K θ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : 0 ≤ s) (hST : S < T)
    (huS : u < S) (ha : s ≤ u-(S-u))
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (j : ℕ) (hj : 4 ≤ j)
    (hC : 1 ≤ C) (hθ : 0 < θ)
    (hCone : ∀ t ∈ Ico s S, ∀ n, properConeTail μ S Z t n ≤ C)
    (hNear : θ*C ≤ properConeTail μ S Z u j)
    (hBig : (12*Real.exp (2*K)/(μ*(1-μ))/θ)^4 < C) :
    K < (∫ t in u-(S-u)..u, negPart (Z t) (j-1)) ∧
      K < (∫ t in u..u+(S-u)/2, shellPos (Z t) (j-1)) := by
  have hnocap (h : (∫ t in u-(S-u)..u, negPart (Z t) (j-1)) ≤ K ∨
      (∫ t in u..u+(S-u)/2, shellPos (Z t) (j-1)) ≤ K) : False := by
    let L := 12*Real.exp (2*K)/(μ*(1-μ))/θ
    have hCn : 0 ≤ C := zero_le_one.trans hC
    have hLn : 0 ≤ L := div_nonneg (div_nonneg
      (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (mul_nonneg hμ.le (sub_pos.mpr hμ1).le)) hθ.le
    have hh := proper_cone_tail_le_of_local_age_alternative hμ hμ1 hs hST huS ha
      hZ j hj hC hCone h
    have hstep : C ≤ L * C^(3/4:ℝ) := by
      apply (mul_le_mul_iff_left₀ hθ).mp
      refine ((mul_comm C θ).le.trans (hNear.trans hh)).trans_eq ?_
      dsimp [L]
      field_simp
    have hclose := close_three_quarter_bound (K₀ := 0) hCn hLn (hstep.trans (le_max_right _ _))
    rw [max_eq_right (pow_nonneg hLn _)] at hclose
    exact (not_lt_of_ge hclose) hBig
  exact ⟨lt_of_not_ge (fun h => hnocap (Or.inl h)),lt_of_not_ge (fun h => hnocap (Or.inr h))⟩

set_option maxHeartbeats 1400000 in
/-- Any nonextendible solution presents the local two-sided obstruction
arbitrarily far out, at an exact proper cone maximizer. The adjacent shells then have
the asserted hot-successor / bounded-predecessor separation. -/
theorem nonextendible_remote_exact_max_two_sided_exposure {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (L K : ℝ) :
    ∃ S ∈ Ioo s T, ∃ u ∈ Ico s S, ∃ j ≥ N,
      L < properConeSup μ s S Z ∧
      properConeTail μ S Z u (j+1) = properConeSup μ s S Z ∧
      1 ≤ (S-u)*(-Z u j) ∧ (S-u)*(-Z u j) ≤ (1-μ)⁻¹ ∧
      (1-μ)*properConeSup μ s S Z ≤ ((S-u)*Z u (j+1))^2 ∧
      K < (∫ t in u-(S-u)..u, negPart (Z t) j) ∧
      K < (∫ t in u..u+(S-u)/2, shellPos (Z t) j) := by
  let m := (s+T)/2
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  have hmT : m < T := by dsimp [m]; linarith only [hs.2]
  have hEarly : ContinuousOn Z (Icc s m) := fun t ht =>
    ((hZ t ⟨hs.1.trans ht.1,ht.2.trans_lt hmT⟩).mono
      (show Icc s m ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hmT⟩)).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hEarly
  let P := max (T^2*B^2) (T^2*D^2/μ^(N+4))
  let Q := max (max 1 L) (max (2*P) ((12*Real.exp (2*K)/(μ*(1-μ))/(1/2:ℝ))^4))
  have hLarge : ∃ S ∈ Ioo s T, Q < properConeSup μ s S Z := by
    by_contra! hCap
    apply hNo
    refine extend_of_proper_cone_feedback (K₀ := Q) (K := 0) hμ hμ1 hs le_rfl hZ ?_
    intro S hS t ht n
    have hcont : ContinuousOn Z (Icc s S) := fun v hv =>
      ((hZ v ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩).mono
        (show Icc s S ⊆ Ico 0 T from fun _ hw => ⟨hs.1.trans hw.1,hw.2.trans_lt hS.2⟩)).continuousWithinAt
    exact (((proper_cone_sup_controls hμ.le hμ1.le hS.1 hcont).2 t ht n).trans
      (hCap S hS)).trans (le_max_left _ _)
  obtain ⟨S,hS,hQ⟩ := hLarge
  let C := properConeSup μ s S Z
  have hC1 : 1 ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ.le
  have hP : P < (1/2:ℝ)*C := by
    have h := (le_max_left (2*P) _).trans_lt ((le_max_right _ _).trans_lt hQ)
    change 2*P < C at h
    linarith
  have hHalf : (1/2:ℝ)*C < C := by linarith
  have hcont : ContinuousOn Z (Icc s S) := fun v hv =>
    ((hZ v ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩).mono
      (show Icc s S ⊆ Ico 0 T from fun _ hw => ⟨hs.1.trans hw.1,hw.2.trans_lt hS.2⟩)).continuousWithinAt
  have hctrl := (proper_cone_sup_controls hμ.le hμ1.le hS.1 hcont).2
  haveI : Nonempty ({t : ℝ // t ∈ Ico s S} × ℕ) := ⟨(⟨s,le_rfl,hS.1⟩,0)⟩
  obtain ⟨_,⟨⟨⟨v,hv⟩,i⟩,rfl⟩,hPos⟩ := exists_lt_of_lt_csSup
    (show (Set.range (fun p : {t : ℝ // t ∈ Ico s S} × ℕ =>
      properConeTail μ S Z p.1 p.2)).Nonempty from Set.range_nonempty _) hHalf
  have hPos' : 0 < properConeTail μ S Z v i := by
    have hh : 0 < (1/2:ℝ)*C := by linarith
    exact hh.trans hPos
  obtain ⟨u,hu,n,hMax⟩ := proper_cone_pos_sup_attained hμ.le hμ1.le hS.1 hcont hv i hPos'
  have hNear : (1/2:ℝ)*C < properConeTail μ S Z u n := by rwa [hMax]
  have hu0 := hs.1.trans hu.1
  have huT := hu.2.trans hS.2
  have htr : (S-u)^2 ≤ T^2 := pow_le_pow_left₀ (sub_nonneg.mpr hu.2.le) (by linarith [hS.2,hu0]) 2
  have htn : 0 ≤ frozenTailEnergy μ n (Z u) := tsum_nonneg fun _ => by positivity
  have hn : N+4 < n := by
    by_contra! hle
    have hcap : μ^n*frozenTailEnergy μ n (Z u) ≤ D^2 := by
      have hh := frozenTailEnergy_physical_remainder hμ.le hμ1.le n (Z u)
      rw [terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨hu0,huT⟩] at hh
      exact hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun i _ =>
        mul_nonneg (pow_nonneg hμ.le i) (sq_nonneg _))))
    have he : frozenTailEnergy μ n (Z u) ≤ D^2/μ^(N+4) := by
      apply (le_div_iff₀ (pow_pos hμ _)).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hμ.le hμ1.le hle) htn).trans hcap
    have hh := mul_le_mul htr he htn (sq_nonneg T)
    have hbound : properConeTail μ S Z u n ≤ P := by
      unfold properConeTail
      rw [←mul_div_assoc] at hh
      exact hh.trans (le_max_right _ _)
    exact (not_lt_of_ge hbound) (hP.trans hNear)
  have ha : s ≤ u-(S-u) := by
    by_contra! haa
    have hum : u ≤ m := by dsimp [m]; linarith only [haa,hS.2]
    have htail : frozenTailEnergy μ n (Z u) ≤ ‖Z u‖^2 := by
      refine (frozenTailEnergy_le_critical_tail hμ.le hμ1.le n (Z u)).trans ?_
      rw [norm_sq_eq_tsum]
      have he := (summable_sq (Z u)).sum_add_tsum_nat_add n
      simp_rw [Nat.add_comm _ n] at he
      linarith only [he, Finset.sum_nonneg (fun k (_ : k ∈ Finset.range n) =>
        sq_nonneg (Z u k))]
    have hh := htail.trans (pow_le_pow_left₀ (norm_nonneg _) (hB u ⟨hu.1,hum⟩) 2)
    exact (not_lt_of_ge ((mul_le_mul htr hh htn (sq_nonneg T)).trans (le_max_left _ _))) (hP.trans hNear)
  let j := n-1
  have hj : j+1 = n := by dsimp [j]; omega
  have hCut : (12*Real.exp (2*K)/(μ*(1-μ))/(1/2:ℝ))^4 < C :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hQ)
  have hexp := proper_cone_near_max_forces_local_two_sided_exposure hμ hμ1 hs.1 hS.2 hu.2 ha
    hZ n (by omega) hC1 (by norm_num : (0:ℝ) < 1/2) hctrl hNear.le hCut
  have hjmax : properConeTail μ S Z u (j+1) = properConeSup μ s S Z := by rwa [hj]
  have hsu : s < u := by linarith only [ha,hu.2]
  have hlocal : IsLocalMax (fun t => properConeTail μ S Z t (j+1)) u := by
    filter_upwards [Ioo_mem_nhds hsu hu.2] with t ht
    exact (hctrl t ⟨ht.1.le,ht.2⟩ _).trans_eq hjmax.symm
  have hhot : 0 < frozenTailEnergy μ (j+1) (Z u) := by
    have hpos : 0 < properConeTail μ S Z u (j+1) := by rw [hjmax]; linarith
    exact pos_of_mul_pos_right hpos (sq_nonneg (S-u))
  obtain ⟨hch,hcap,hbig⟩ := maximum_charge_spatial_bounds hμ hμ1 hZ
    ⟨hs.1.trans_lt hsu,huT⟩ hu.2 j hlocal hhot
    ((hctrl u hu (j+2)).trans_eq hjmax.symm)
  refine ⟨S,hS,u,hu,j,by dsimp [j]; omega,
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hQ),hjmax,hch,hcap, ?_,hexp⟩
  rwa [← hjmax]

/-- The half-supremum statement follows from the exact maximizer theorem. -/
theorem nonextendible_remote_near_max_two_sided_exposure {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (L K : ℝ) :
    ∃ S ∈ Ioo s T, ∃ u ∈ Ico s S, ∃ j ≥ N,
      L < properConeSup μ s S Z ∧
      (1/2:ℝ)*properConeSup μ s S Z ≤ properConeTail μ S Z u (j+1) ∧
      K < (∫ t in u-(S-u)..u, negPart (Z t) j) ∧
      K < (∫ t in u..u+(S-u)/2, shellPos (Z t) j) := by
  obtain ⟨S,hS,u,hu,j,hj,hL,hm,_,_,_,he⟩ :=
    nonextendible_remote_exact_max_two_sided_exposure hμ hμ1 hs hZ hNo N L K
  refine ⟨S,hS,u,hu,j,hj,hL,?_,he⟩
  have hnon : 0 ≤ properConeTail μ S Z u (j+1) := by
    unfold properConeTail frozenTailEnergy
    positivity
  rw [←hm]
  linarith

set_option maxHeartbeats 2200000 in
/-- It suffices that, for each shell and each late time, at least one of
its negative-before and positive-after exposures is uniformly bounded.
The two tests act on the same predecessor of each tail. -/
theorem extend_of_two_sided_age_alternative {μ T s K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hAge : ∀ u ∈ Ico s T, ∀ j : ℕ,
      (∫ t in max s (2*u-T)..u, negPart (Z t) j) ≤ K ∨
      (∫ t in u..(u+T)/2, shellPos (Z t) j) ≤ K) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  let m := (s+T)/2
  let D := ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  let J : ℝ := 3*Real.exp (2*K)/(μ*(1-μ))
  let Ko := 4*J
  have hJ : 0 ≤ J := div_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
    (mul_nonneg hμ.le (sub_nonneg.mpr hμ1.le))
  have hKo : 0 ≤ Ko := by dsimp [Ko]; positivity
  have hmT : m < T := by dsimp [m]; linarith only [hs.2]
  have hEarly : ContinuousOn Z (Icc s m) := fun t ht =>
    ((hZ t ⟨hs.1.trans ht.1,ht.2.trans_lt hmT⟩).mono
      (show Icc s m ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hmT⟩)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hEarly
  let K₀ := max Ko (max (T^2*M^2) (T^2*D^2/μ^3))
  refine extend_of_proper_cone_feedback (K₀ := K₀) hμ hμ1 hs hKo hZ ?_
  intro S hS u hu j
  have hScont : ContinuousOn Z (Icc s S) := fun t ht =>
    ((hZ t ⟨hs.1.trans ht.1,ht.2.trans_lt hS.2⟩).mono
      (show Icc s S ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
  obtain ⟨_,hSup⟩ := proper_cone_sup_controls hμ.le hμ1.le hS.1 hScont
  let C := max 1 (properConeSup μ s S Z)
  let A := S-u
  let a := u-A
  let b := u+A/2
  have hC : 1 ≤ C := le_max_left _ _
  have hA : 0 < A := sub_pos.mpr hu.2
  have hu0 := hs.1.trans hu.1
  have huT := hu.2.trans hS.2
  have hT : 0 < T := hu0.trans_lt huT
  have hA2 : A^2 ≤ T^2 :=
    pow_le_pow_left₀ hA.le (by dsimp [A]; linarith [hS.2,hu0]) 2
  have htnon : 0 ≤ frozenTailEnergy μ j (Z u) := tsum_nonneg fun _ => by positivity
  by_cases ha : s ≤ a
  · by_cases hj : 4 ≤ j
    · have hau : a < u := by dsimp [a]; linarith
      have hub : u < b := by dsimp [b]; linarith
      have hAgeLocal : (∫ t in a..u, negPart (Z t) (j-1)) ≤ K ∨
          (∫ t in u..b, shellPos (Z t) (j-1)) ≤ K := by
        rcases hAge u ⟨hu.1,huT⟩ (j-1) with hNeg | hPos
        · have hleft : max s (2*u-T) ≤ a := by
            apply max_le ha
            dsimp [a,A]
            linarith only [hS.2]
          have ha0 : 0 ≤ max s (2*u-T) := hs.1.trans (le_max_left _ _)
          have hcont : ContinuousOn Z (Icc (max s (2*u-T)) u) := fun t ht =>
            ((hZ t ⟨ha0.trans ht.1,ht.2.trans_lt huT⟩).mono
              (show Icc (max s (2*u-T)) u ⊆ Ico 0 T from fun _ hv => ⟨ha0.trans hv.1,hv.2.trans_lt huT⟩)).continuousWithinAt
          have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
          have hnc : ContinuousOn (fun t => negPart (Z t) (j-1)) (Icc (max s (2*u-T)) u) :=
            hmax.comp_continuousOn ((((coord (j-1)).continuous.comp_continuousOn hcont).neg).prodMk continuousOn_const)
          exact Or.inl ((intervalIntegral.integral_mono_interval (μ := volume) hleft
            hau.le le_rfl (Eventually.of_forall (fun _ => le_max_right _ _))
            (hnc.intervalIntegrable_of_Icc (hleft.trans hau.le))).trans hNeg)
        · have hright : b ≤ (u+T)/2 := by dsimp [b,A]; linarith only [hS.2]
          have hmidT : (u+T)/2 < T := by linarith only [huT]
          have hcont : ContinuousOn Z (Icc u ((u+T)/2)) := fun t ht =>
            ((hZ t ⟨hu0.trans ht.1,ht.2.trans_lt hmidT⟩).mono
              (show Icc u ((u+T)/2) ⊆ Ico 0 T from fun _ hv => ⟨hu0.trans hv.1,hv.2.trans_lt hmidT⟩)).continuousWithinAt
          exact Or.inr ((intervalIntegral.integral_mono_interval (μ := volume)
            le_rfl hub.le hright (Eventually.of_forall (fun _ => le_max_right _ _))
            ((continuousOn_shellPos hcont (j-1)).intervalIntegrable_of_Icc (hub.le.trans hright))).trans hPos)
      have hc : properConeTail μ S Z u j ≤ Ko*C^(3/4:ℝ) := by
        have hh := proper_cone_tail_le_of_local_age_alternative hμ hμ1 hs.1 hS.2 hu.2 ha
          hZ j hj hC (fun t ht n => (hSup t ht n).trans (le_max_right _ _)) hAgeLocal
        convert hh using 1
        dsimp [Ko,J]
        ring
      by_cases hSup1 : 1 ≤ properConeSup μ s S Z
      · rw [show C = properConeSup μ s S Z from max_eq_right hSup1] at hc
        exact hc.trans (le_max_right _ _)
      · rw [show C = 1 from max_eq_left (le_of_not_ge hSup1), Real.one_rpow, mul_one] at hc
        exact hc.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hcap : μ^j*frozenTailEnergy μ j (Z u) ≤ D^2 := by
        have hh := frozenTailEnergy_physical_remainder hμ.le hμ1.le j (Z u)
        rw [terminalPhysicalScale_norm_conserved hμ.le hμ1.le hZ ⟨hu0,huT⟩] at hh
        exact hh.le.trans (sub_le_self _ (Finset.sum_nonneg (fun n _ =>
          mul_nonneg (pow_nonneg hμ.le n) (sq_nonneg _))))
      have he : frozenTailEnergy μ j (Z u) ≤ D^2/μ^3 := by
        apply (le_div_iff₀ (pow_pos hμ _)).2
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hμ.le hμ1.le (by omega)) htnon).trans hcap
      change A^2*frozenTailEnergy μ j (Z u) ≤ _
      exact ((mul_le_mul hA2 he htnon (sq_nonneg T)).trans_eq (by ring)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  · have hum : u ≤ m := by dsimp [a,A,m] at *; linarith only [lt_of_not_ge ha,hS.2]
    have htail : frozenTailEnergy μ j (Z u) ≤ ‖Z u‖^2 := by
      refine (frozenTailEnergy_le_critical_tail hμ.le hμ1.le j (Z u)).trans ?_
      rw [norm_sq_eq_tsum]
      have he := (summable_sq (Z u)).sum_add_tsum_nat_add j
      simp_rw [Nat.add_comm _ j] at he
      linarith only [he, Finset.sum_nonneg (fun k (_ : k ∈ Finset.range j) =>
        sq_nonneg (Z u k))]
    have hh := htail.trans (pow_le_pow_left₀ (norm_nonneg _) (hM u ⟨hu.1,hum⟩) 2)
    change A^2*frozenTailEnergy μ j (Z u) ≤ _
    exact (mul_le_mul hA2 hh htnon (sq_nonneg T)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))

/-- A singularity must produce arbitrarily large negative-before and
positive-after exposures on the very same shell, separated at a single
proper time. -/
theorem nonextendible_same_shell_two_sided_exposure {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (K : ℝ) :
    ∃ u ∈ Ico s T, ∃ k : ℕ,
      K < (∫ t in max s (2*u-T)..u, negPart (Z t) k) ∧
      K < (∫ t in u..(u+T)/2, shellPos (Z t) k) := by
  by_contra! hh
  exact hNo (extend_of_two_sided_age_alternative hμ hμ1 hs hZ (fun u hu k => by
    by_cases hn : (∫ t in max s (2*u-T)..u, negPart (Z t) k) ≤ K
    · exact Or.inl hn
    · exact Or.inr (hh u hu k (lt_of_not_ge hn))))


/-- These two large exposures occur arbitrarily far out, on a shell
which was still negative at the prescribed proper start time. -/
theorem nonextendible_remote_same_shell_two_sided_exposure {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (K : ℝ) :
    ∃ u ∈ Ico s T, ∃ j ≥ N, Z s j < 0 ∧
      K < (∫ t in max s (2*u-T)..u, negPart (Z t) j) ∧
      K < (∫ t in u..(u+T)/2, shellPos (Z t) j) := by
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
  obtain ⟨u,hu,j,hleft,hj⟩ := nonextendible_same_shell_two_sided_exposure hμ hμ1 hs hZ hNo K'
  have hjL : L ≤ j := by
    by_contra! hh
    let b := (u+T)/2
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
    (le_max_left _ _).trans_lt hleft,(le_max_left _ _).trans_lt hj⟩


end Obukhov
