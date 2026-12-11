import Obukhov.FlipSuccessorPressure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

open Set Filter MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

private lemma firstHit_arctan_le_self {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ s := by
  have hh := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt) (C := 1)
    (fun t _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply (div_le_one (by positivity : 0 < 1+t^2)).2
      exact le_add_of_nonneg_right (sq_nonneg t))
    ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩
  simpa [Real.norm_eq_abs,abs_of_nonneg (Real.arctan_nonneg.mpr hs),abs_of_nonneg hs] using hh

/-- Reciprocal angular chart for a negative flipper and negative successor.
With a nonpositive older shell, reaching the zero costs successor exposure. -/
theorem flipSuccessor_angle_cost {a b : ℝ} (hab : a ≤ b)
    {x w A C : ℝ → ℝ} (hA : ContinuousOn A (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hx : ∀ t ∈ Icc a b, 0 ≤ x t)
    (hw : ∀ t ∈ Icc a b, 0 < w t)
    (ha : ∀ t ∈ Icc a b, 0 ≤ A t)
    (hc : ∀ t ∈ Icc a b, 0 ≤ C t)
    (hxd : ∀ t ∈ Icc a b, HasDerivWithinAt x (A t*x t-(w t)^2) (Icc a b) t)
    (hwd : ∀ t ∈ Icc a b, HasDerivWithinAt w (x t*w t-C t) (Icc a b) t)
    (hb : x b = 0) :
    Real.arctan (x a/w a) ≤ ∫ t in a..b, w t := by
  let D := fun t => (A t*x t*w t+x t*C t)/((x t)^2+(w t)^2)
  let φ := fun t => Real.arctan (x t/w t)
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hxd t ht).continuousWithinAt
  have hwc : ContinuousOn w (Icc a b) := fun t ht => (hwd t ht).continuousWithinAt
  have hden (t : ℝ) (ht : t ∈ Icc a b) : 0 < (x t)^2+(w t)^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hw t ht))
  have hDc : ContinuousOn D (Icc a b) :=
    (((hA.mul hxc).mul hwc).add (hxc.mul hC)).div
      ((hxc.pow 2).add (hwc.pow 2)) (fun t ht => (hden t ht).ne')
  have hφc : ContinuousOn φ (Icc a b) :=
    Real.continuous_arctan.comp_continuousOn (hxc.div hwc fun t ht => (hw t ht).ne')
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt φ (D t-w t) (Icc a b) t := by
    have hh := (Real.hasDerivAt_arctan (x t/w t)).comp_hasDerivWithinAt t
      ((hxd t ht).div (hwd t ht) (hw t ht).ne')
    convert hh using 1
    dsimp [D]
    have hpos : 0 < 1+(x t/w t)^2 := by positivity
    have hform : 1/(1+(x t/w t)^2) = (w t)^2/((x t)^2+(w t)^2) := by
      field_simp [(hden t ht).ne',(hw t ht).ne',hpos.ne']
      rw [add_comm ((w t)^2), div_self (hden t ht).ne']
    rw [hform]
    field_simp [(hden t ht).ne',(hw t ht).ne']
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hφc
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hDc.sub hwc).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_sub (hDc.intervalIntegrable_of_Icc hab)
    (hwc.intervalIntegrable_of_Icc hab)] at hh
  have hDb : 0 ≤ ∫ t in a..b, D t :=
    intervalIntegral.integral_nonneg hab (fun t ht => div_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (ha t ht) (hx t ht)) (hw t ht).le)
        (mul_nonneg (hx t ht) (hc t ht))) (hden t ht).le)
  have hφb : φ b = 0 := by simp [φ,hb]
  rw [hφb] at hh
  change Real.arctan (x a/w a) ≤ _
  linarith only [hh,hDb]

private lemma flipFirstHit_cont_negPart {Z : ℝ → L2} {S : Set ℝ}
    (hc : ContinuousOn Z S) (k : ℕ) : ContinuousOn (fun t => negPart (Z t) k) S :=
  (continuous_id.max (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))).comp_continuousOn
    (((coord k).continuous.comp_continuousOn hc).neg)

/-- On the left-selected branch, a charged flipper whose successor is still
negative at the zero already forces more than unit successor exposure before
the zero. The controlling quantity is the two-site angle, not a sign order. -/
theorem flip_lobe_forces_prior_successor_exposure {μ T a σ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (haσ : a ≤ σ) (hσ : σ < T) (k : ℕ)
    (hz : Z σ (k+3) = 0)
    (hneg : ∀ t ∈ Icc a σ, Z t (k+3) ≤ 0)
    (hold : Z σ (k+2) ≤ 0) (hnext : Z σ (k+4) < 0)
    (hcharge : 2 < ∫ t in a..σ, negPart (Z t) (k+3)) :
    1 < ∫ t in a..σ, negPart (Z t) (k+4) := by
  let r := Real.sqrt μ
  let x := fun t => -(Z t (k+3))
  let y := fun t => -(Z t (k+4))
  let w := fun t => r*y t
  let A := fun t => -(Z t (k+2))
  let C := fun t => r*(μ*(Z t (k+5))^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hr1 : r ≤ 1 := by dsimp [r]; simpa using Real.sqrt_le_sqrt hμ1
  have hs0 : 0 ≤ σ := ha.trans haσ
  have hd {u v : ℝ} (hu : 0 ≤ u) (hv : v < T) (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivWithinAt Z (F μ (Z t)) (Icc u v) t :=
    (hZ t ⟨hu.trans ht.1,ht.2.trans_lt hv⟩).mono
      (show Icc u v ⊆ Ico 0 T from fun _ h => ⟨hu.trans h.1,h.2.trans_lt hv⟩)
  have hcomp (t : ℝ) (ht : t ∈ Icc a σ) (j : ℕ) :=
    ahead_le hμ.le ht.2 (hd (ha.trans ht.1) hσ) j
  have hA0 (t : ℝ) (ht : t ∈ Icc a σ) : 0 ≤ A t := by
    by_contra! hh
    exact (not_lt_of_ge (neg_nonneg.mpr hold)) <|
      (hcomp t ht k).trans_lt (mul_neg_of_neg_of_pos hh (Real.exp_pos _))
  have hy (t : ℝ) (ht : t ∈ Icc a σ) : 0 < y t := by
    by_contra! hh
    have hb := (hcomp t ht (k+2)).trans (mul_nonpos_of_nonpos_of_nonneg (by
      simpa only [y,Nat.add_assoc] using hh) (Real.exp_nonneg _))
    exact (not_le_of_gt (neg_pos.mpr hnext)) (by simpa only [Nat.add_assoc] using hb)
  have hZc : ContinuousOn Z (Icc a σ) := fun t ht => (hd ha hσ t ht).continuousWithinAt
  have hcc (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc a σ) :=
    (coord j).continuous.comp_continuousOn hZc
  have hxc : ContinuousOn x (Icc a σ) := (hcc _).neg
  have hyc : ContinuousOn y (Icc a σ) := (hcc _).neg
  have hx0 (t : ℝ) (ht : t ∈ Icc a σ) : 0 ≤ x t := neg_nonneg.mpr (hneg t ht)
  have hxEq : (∫ t in a..σ, x t) = ∫ t in a..σ, negPart (Z t) (k+3) :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le haσ] at ht
      exact (max_eq_left (hx0 t ht)).symm)
  have hyEq : (∫ t in a..σ, y t) = ∫ t in a..σ, negPart (Z t) (k+4) :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le haσ] at ht
      exact (max_eq_left (hy t ht).le).symm)
  rw [← hxEq] at hcharge
  rw [← hyEq]
  by_contra! hbad
  have hex : ∃ t ∈ Icc a σ, 2*y t < x t := by
    by_contra! hcontra
    have hh := intervalIntegral.integral_mono_on (μ := volume) haσ
      (hxc.intervalIntegrable_of_Icc haσ)
      ((continuousOn_const.mul hyc).intervalIntegrable_of_Icc haσ) hcontra
    rw [intervalIntegral.integral_const_mul] at hh
    linarith only [hcharge,hh,hbad]
  obtain ⟨t,ht,hxy⟩ := hex
  have hsub : Icc t σ ⊆ Icc a σ := Icc_subset_Icc_left ht.1
  have hWpos (u : ℝ) (hu : u ∈ Icc t σ) : 0 < w u := mul_pos hr (hy u (hsub hu))
  have hangle := flipSuccessor_angle_cost ht.2
    ((hcc (k+2)).neg.mono hsub : ContinuousOn A (Icc t σ))
    ((continuousOn_const.mul (continuousOn_const.mul ((hcc (k+5)).pow 2))).mono hsub :
      ContinuousOn C (Icc t σ))
    (fun u hu => hx0 u (hsub hu)) hWpos (fun u hu => hA0 u (hsub hu))
    (fun u _ => by dsimp [C]; positivity)
    (fun u hu => by
      have hh := (hasDerivWithinAt_coord (hd (ha.trans ht.1) hσ u hu) (k+3)).neg
      rw [F_apply,prev_succ] at hh
      convert hh using 1
      dsimp [A,x,w,y,r]
      rw [mul_pow,Real.sq_sqrt hμ.le]
      ring)
    (fun u hu => by
      have hh := ((hasDerivWithinAt_coord (hd (ha.trans ht.1) hσ u hu) (k+4)).neg).const_mul r
      rw [F_apply,prev_succ] at hh
      convert hh using 1
      dsimp [x,w,y,C]
      ring)
    (by simp [x,hz])
  have hratio : 2 < x t/w t := (lt_div_iff₀ (hWpos t ⟨le_rfl,ht.2⟩)).2
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hy t ht).le hr1) (by norm_num)).trans_lt hxy)
  have hh : 1 < Real.arctan (2:ℝ) := by
    have hhalf := firstHit_arctan_le_self (show (0:ℝ) ≤ (2:ℝ)⁻¹ by norm_num)
    have hsum := Real.arctan_inv_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith only [Real.pi_gt_three,hsum,hhalf,show (2:ℝ)⁻¹ = 1/2 by norm_num]
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) ht.1 ht.2 le_rfl
    ((ae_restrict_mem measurableSet_Ioc).mono (fun u hu => (hy u ⟨hu.1.le,hu.2⟩).le))
    (hyc.intervalIntegrable_of_Icc haσ)
  change Real.arctan (x t/w t) ≤ ∫ u in t..σ, r*y u at hangle
  rw [intervalIntegral.integral_const_mul] at hangle
  have hwt := mul_le_mul_of_nonneg_left hmono hr.le
  have hlast : r*(∫ u in a..σ, y u) ≤ 1 := (mul_le_mul_of_nonneg_left hbad hr.le).trans (by simpa using hr1)
  exact (not_lt_of_ge hlast) (((hh.trans (Real.arctan_lt_arctan hratio)).trans_le hangle).trans_le hwt)


/-- The successor's first unit negative-exposure time is strictly earlier
than the left-selected charged zero. -/
theorem flip_lobe_forces_successor_first_hit_before {μ T a σ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (haσ : a ≤ σ) (hσ : σ < T) (k : ℕ)
    (hz : Z σ (k+3) = 0)
    (hneg : ∀ t ∈ Icc a σ, Z t (k+3) ≤ 0)
    (hold : Z σ (k+2) ≤ 0) (hnext : Z σ (k+4) < 0)
    (hcharge : 2 < ∫ t in a..σ, negPart (Z t) (k+3)) :
    ∃ τ ∈ Ioo 0 σ, negExposure Z (k+4) τ = 1 ∧
      ∀ t ∈ Ico 0 τ, negExposure Z (k+4) t < 1 := by
  let H := negExposure Z (k+4)
  let f := fun t => negPart (Z t) (k+4)
  have hs0 : 0 ≤ σ := ha.trans haσ
  have hZc : ContinuousOn Z (Icc 0 σ) := fun t ht =>
    ((hZ t ⟨ht.1,ht.2.trans_lt hσ⟩).mono
      (fun _ ht' => ⟨ht'.1,ht'.2.trans_lt hσ⟩)).continuousWithinAt
  have hf : ContinuousOn f (Icc 0 σ) := flipFirstHit_cont_negPart hZc _
  have hi : IntegrableOn f (uIcc 0 σ) volume := by
    rw [uIcc_of_le hs0, ← intervalIntegrable_iff_integrableOn_Icc_of_le hs0]
    exact hf.intervalIntegrable_of_Icc hs0
  have hcont : ContinuousOn H (Icc 0 σ) := by
    have hh := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hs0] at hh
    exact hh
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have hHσ : 1 < H σ := by
    apply (flip_lobe_forces_prior_successor_exposure hμ hμ1 hZ ha haσ hσ k hz hneg hold hnext hcharge).trans_le
    exact intervalIntegral.integral_mono_interval (μ := volume) ha haσ le_rfl
      (Eventually.of_forall fun _ => le_max_right _ _) (hf.intervalIntegrable_of_Icc hs0)
  let S := Icc 0 σ ∩ H ⁻¹' ({1} : Set ℝ)
  have hS0 : S.Nonempty := (intermediate_value_Icc hs0 hcont) (by simp [hH0,hHσ.le])
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨τ,hτ,hleast⟩ := hSc.exists_isLeast hS0
  have hτeq : H τ = 1 := hτ.2
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1.1 (by intro he; rw [← he,hH0] at hτeq; norm_num at hτeq)
  have hτσ : τ < σ := lt_of_le_of_ne hτ.1.2 (by intro he; rw [he] at hτeq; linarith)
  refine ⟨τ,⟨hτ0,hτσ⟩,hτeq,fun t ht => ?_⟩
  by_contra! hh
  obtain ⟨v,hv,hve⟩ := (intermediate_value_Icc ht.1
    (hcont.mono (Icc_subset_Icc_right (ht.2.trans hτσ).le))) (show 1 ∈ Icc (H 0) (H t) from by
      rw [hH0]
      exact ⟨by norm_num,hh⟩)
  exact (not_lt_of_ge (hleast ⟨⟨hv.1,hv.2.trans (ht.2.trans hτσ).le⟩,hve⟩)) (hv.2.trans_lt ht.2)

end Obukhov
