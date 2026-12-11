import Obukhov.ExposurePhysical
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Proper physical energy and coordinate terminal traces. -/

open Filter Set
open scoped Topology InnerProductSpace NNReal

noncomputable section

namespace Obukhov

private lemma terminal_pow_abs_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    |r^j| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hr0 _)]; exact pow_le_one₀ hr0 hr1

/-- Transform a critical shell vector to its physical geometric scale. -/
def terminalPhysicalScale (μ : ℝ) (hμ : μ ≤ 1) : L2 →L[ℝ] L2 :=
  wmul (fun k => (Real.sqrt μ)^k)
    (terminal_pow_abs_le_one (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hμ))

@[simp] theorem terminalPhysicalScale_apply {μ : ℝ} (hμ : μ ≤ 1) (z : L2) (k : ℕ) :
    terminalPhysicalScale μ hμ z k = (Real.sqrt μ)^k*z k := rfl

theorem terminalPhysicalScale_sq {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : L2) :
    ‖terminalPhysicalScale μ hμ1 z‖^2 = ∑' k : ℕ, μ^k*(z k)^2 := by
  rw [norm_sq_eq_tsum]
  congr 1
  funext k
  rw [terminalPhysicalScale_apply, mul_pow, ←pow_mul, Nat.mul_comm k 2,
    pow_mul, Real.sq_sqrt hμ0]

private lemma physical_quadratic {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : L2) :
    ‖terminalPhysicalScale μ hμ1 z‖^2 =
      ⟪wmul (fun k => μ^k) (terminal_pow_abs_le_one hμ0 hμ1) z, z⟫_ℝ := by
  rw [terminalPhysicalScale_sq hμ0 hμ1, inner_wmul]
  congr 1
  funext k
  ring

private lemma physical_inner_zero {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (z : L2) :
    ⟪wmul (fun k => μ^k) (terminal_pow_abs_le_one hμ0 hμ1) z, F μ z⟫_ℝ = 0 := by
  rw [inner_wmul_F]
  simp [pow_succ',sub_self]

private lemma traces_closed {μ T S : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hS : S < T) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 S) t :=
  fun t ht => (hZ t ⟨ht.1,ht.2.trans_lt hS⟩).mono
    (fun _ hs => ⟨hs.1,hs.2.trans_lt hS⟩)

/-- The physical weighted norm is exactly conserved on every proper interval. -/
theorem terminalPhysicalScale_norm_conserved {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖terminalPhysicalScale μ hμ1 (Z t)‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖ := by
  let D := wmul (fun k => μ^k) (terminal_pow_abs_le_one hμ0 hμ1)
  let P := fun s : ℝ => ⟪D (Z s), Z s⟫_ℝ
  have hcl := traces_closed hZ ht.2
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt P 0 (Icc 0 t) s := by
    intro s hs
    have h1 := hcl s hs
    have hD : HasDerivWithinAt (fun u => D (Z u)) (D (F μ (Z s))) (Icc 0 t) s := by
      simpa [Function.comp_def] using D.hasFDerivAt.comp_hasDerivWithinAt s h1
    have hh := hD.inner ℝ h1
    have hsym : ⟪D (F μ (Z s)), Z s⟫_ℝ = ⟪D (Z s), F μ (Z s)⟫_ℝ :=
      inner_wmul_symm _ _ _ _
    rw [hsym, show ⟪D (Z s), F μ (Z s)⟫_ℝ = 0 from physical_inner_zero hμ0 hμ1 _,zero_add] at hh
    exact hh
  have hp : ‖P t-P 0‖ ≤ 0 := by
    have hh := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd (C := 0) (fun _ _ => by simp) ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩
    simpa using hh
  have hP : P t = P 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hp (norm_nonneg _)))
  have he : ‖terminalPhysicalScale μ hμ1 (Z t)‖^2 = ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 := by
    rw [physical_quadratic hμ0 hμ1, physical_quadratic hμ0 hμ1]
    exact hP
  nlinarith only [he,norm_nonneg (terminalPhysicalScale μ hμ1 (Z t)),
    norm_nonneg (terminalPhysicalScale μ hμ1 (Z 0))]

/-- Each fixed shell is uniformly Lipschitz all the way up to a finite open
endpoint. No uniform critical norm or energy tightness assumption is needed. -/
theorem terminalCoordinate_lipschitz {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) (k : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun t => Z t k) (Ico 0 T) := by
  let q := Real.sqrt μ
  have hq : 0 < q := Real.sqrt_pos.mpr hμ
  have hq1 : q ≤ 1 := by dsimp [q]; simpa using Real.sqrt_le_sqrt hμ1
  let M := ‖terminalPhysicalScale μ hμ1 (Z 0)‖/(q^(k+1))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcoord (t : ℝ) (ht : t ∈ Ico 0 T) (j : ℕ) (hj : j ≤ k+1) : |Z t j| ≤ M := by
    have h := abs_apply_le (terminalPhysicalScale μ hμ1 (Z t)) j
    rw [terminalPhysicalScale_apply, abs_mul, abs_of_nonneg (pow_nonneg hq.le _),
      terminalPhysicalScale_norm_conserved hμ.le hμ1 hZ ht] at h
    apply (le_div_iff₀ (pow_pos hq _)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq1 hj)
      (abs_nonneg _)).trans h
  have hprev (t : ℝ) (ht : t ∈ Ico 0 T) : |prev (Z t) k| ≤ M := by
    cases k with
    | zero => simpa using hM
    | succ j =>
      exact hcoord t ht j (by omega)
  let L : ℝ≥0 := ⟨(μ+1)*M^2, by positivity⟩
  refine ⟨L, (convex_Ico (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => hasDerivWithinAt_coord (hZ t ht) k) ?_⟩
  intro t ht
  change ‖F μ (Z t) k‖ ≤ (μ+1)*M^2
  rw [Real.norm_eq_abs,F_apply]
  calc
    _ ≤ |μ*(Z t (k+1))^2|+|prev (Z t) k*Z t k| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (μ*(Z t (k+1))^2) (-(prev (Z t) k*Z t k))
    _ = μ*(Z t (k+1))^2+|prev (Z t) k| * |Z t k| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hμ.le,abs_of_nonneg (sq_nonneg _)]
    _ ≤ μ*M^2+M*M := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ hμ.le
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord t ht (k+1) le_rfl) 2
      · exact mul_le_mul (hprev t ht) (hcoord t ht k (by omega)) (abs_nonneg _) hM
    _ = _ := by ring

/-- A terminal trace exists simultaneously at every coordinate. -/
theorem exists_terminal_coordinate_trace {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) :
    ∃ W : ℕ → ℝ, ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (W k)) := by
  have hExt (k : ℕ) : ∃ z : ℝ → ℝ, Continuous z ∧ EqOn (fun t => Z t k) z (Ico 0 T) := by
    obtain ⟨L,hL⟩ := terminalCoordinate_lipschitz hμ hμ1 hZ k
    obtain ⟨z,hz,hEq⟩ := hL.extend_real
    exact ⟨z,hz.continuous,hEq⟩
  choose z hz hEq using hExt
  refine ⟨fun k => z k T, fun k => ?_⟩
  have hm : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ Ico 0 T := eventually_mem_nhdsWithin
  exact ((hz k).continuousAt.continuousWithinAt).congr'
    (hm.mono (fun t ht => (hEq k ht).symm))

/-- Fatou's inequality for the physical terminal trace. The weighted terminal
coordinates are square summable, with physical norm at most the conserved norm. -/
theorem terminal_physical_trace_of_coordinates {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {V : ℕ → ℝ}
    (hV : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (V k))) :
    ∃ W : L2, (∀ k, W k = (Real.sqrt μ)^k * V k) ∧
      ‖W‖ ≤ ‖terminalPhysicalScale μ hμ1 (Z 0)‖ := by
  classical
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  let C := ‖terminalPhysicalScale μ hμ1 (Z 0)‖
  let U : ℝ → L2 := fun t => if t ∈ Ico 0 T then terminalPhysicalScale μ hμ1 (Z t) else 0
  let w : ℕ → ℝ := fun k => (Real.sqrt μ)^k * V k
  have hu : ∀ t, ‖U t‖ ≤ C := by
    intro t
    by_cases ht : t ∈ Ico 0 T
    · simpa only [U,if_pos ht,C] using
        (terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ ht).le
    · rw [show U t = 0 from if_neg ht, norm_zero]
      exact norm_nonneg _
  have hB : Bornology.IsBounded (Set.range U) :=
    isBounded_iff_forall_norm_le.2 ⟨C,by
      rintro x ⟨t,ht⟩
      rw [←ht]
      exact hu t⟩
  have hpoint : Tendsto (fun t => (U t : ℕ → ℝ)) l (𝓝 w) := by
    apply tendsto_pi_nhds.2
    intro k
    have h0 := (hV k).const_mul ((Real.sqrt μ)^k)
    apply h0.congr'
    have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
    filter_upwards [he] with t ht
    rw [show U t = terminalPhysicalScale μ hμ1 (Z t) from if_pos ht,
      terminalPhysicalScale_apply]
  let W : L2 := ⟨w, lp.memℓp_of_tendsto hB hpoint⟩
  exact ⟨W, fun _ => rfl, lp.norm_le_of_tendsto (.of_forall hu) hpoint⟩

/-- If componentwise limiting vectors have the full norm, convergence is
strong in the Hilbert shell space. -/
theorem l2_tendsto_of_coordinates_of_eventual_norm_eq {ι : Type*}
    {l : Filter ι} [l.NeBot] {U : ι → L2} {W : L2}
    (hnorm : ∀ᶠ t in l, ‖U t‖ = ‖W‖)
    (hpoint : ∀ k, Tendsto (fun t => U t k) l (𝓝 (W k))) :
    Tendsto U l (𝓝 W) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  by_contra hevent
  have hfreq : ∃ᶠ t in l, ε ≤ ‖U t-W‖ := by
    change ¬ (∀ᶠ t in l, ¬ ε ≤ ‖U t-W‖)
    simpa only [not_le, ←dist_eq_norm] using hevent
  let l' := l ⊓ 𝓟 {t | ε ≤ ‖U t-W‖}
  haveI : l'.NeBot := frequently_iff_neBot.1 hfreq
  have hd : ∀ᶠ t in l', ε ≤ ‖U t-W‖ := mem_inf_of_right (mem_principal_self _)
  let Q := 4*‖W‖^2-ε^2
  have hsq : ∀ᶠ t in l', ‖U t+W‖^2 ≤ Q := by
    filter_upwards [hnorm.filter_mono (show l' ≤ l from inf_le_left), hd] with t hN hD
    have hp := parallelogram_law_with_norm ℝ (U t) W
    rw [hN] at hp
    have hh := pow_le_pow_left₀ he.le hD 2
    dsimp [Q]
    nlinarith only [hp,hh]
  have hQ : 0 ≤ Q := by
    obtain ⟨t,ht⟩ := hsq.exists
    exact (sq_nonneg _).trans ht
  have hB : ∀ᶠ t in l', ‖U t+W‖ ≤ Real.sqrt Q := by
    filter_upwards [hsq] with t ht
    apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt hQ]
  have hF : Tendsto (fun t => ((U t+W : L2) : ℕ → ℝ)) l'
      (𝓝 (((W+W : L2)) : ℕ → ℝ)) := by
    apply tendsto_pi_nhds.2
    intro k
    exact ((hpoint k).mono_left (show l' ≤ l from inf_le_left)).add_const _
  have hh := lp.norm_le_of_tendsto hB hF
  have hhh := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hWW : ‖W+W‖ = 2*‖W‖ := by
    rw [←two_smul ℝ W, norm_smul]
    norm_num
  rw [hWW,Real.sq_sqrt hQ] at hhh
  dsimp [Q] at hhh
  nlinarith only [hhh,sq_pos_of_pos he]

/-- No physical energy deficit is equivalent to strong convergence to the
weighted terminal trace. -/
theorem terminal_physical_tendsto_iff_no_defect {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
              (𝓝[Ico 0 T] T) (𝓝 (W k))) :
    Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t)) (𝓝[Ico 0 T] T) (𝓝 W) ↔
      ‖W‖ = ‖terminalPhysicalScale μ hμ1 (Z 0)‖ := by
  let l := 𝓝[Ico 0 T] T
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]; exact right_mem_Icc.mpr hT.le)
  have hN : ∀ᶠ t in l, ‖terminalPhysicalScale μ hμ1 (Z t)‖ =
      ‖terminalPhysicalScale μ hμ1 (Z 0)‖ := by
    have he : ∀ᶠ t in l, t ∈ Ico 0 T := eventually_mem_nhdsWithin
    exact he.mono (fun _ ht => terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ ht)
  constructor
  · intro h
    exact tendsto_nhds_unique h.norm (tendsto_const_nhds.congr' (hN.mono (fun _ ht => ht.symm)))
  · intro h
    exact l2_tendsto_of_coordinates_of_eventual_norm_eq
      (hN.mono (fun _ ht => ht.trans h.symm)) hW

/-- A physical terminal shell vector always exists. Its norm can drop,
but cannot exceed the conserved physical norm. -/
theorem exists_terminal_physical_trace {μ T : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) :
    ∃ W : L2, ‖W‖ ≤ ‖terminalPhysicalScale μ hμ1 (Z 0)‖ ∧
      ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
              (𝓝[Ico 0 T] T) (𝓝 (W k)) := by
  obtain ⟨V,hV⟩ := exists_terminal_coordinate_trace hμ0 hμ1 hZ
  obtain ⟨W,hW,hN⟩ := terminal_physical_trace_of_coordinates hμ0.le hμ1 hT hZ hV
  refine ⟨W,hN,fun k => ?_⟩
  simpa only [terminalPhysicalScale_apply,hW k] using (hV k).const_mul ((Real.sqrt μ)^k)

end Obukhov
