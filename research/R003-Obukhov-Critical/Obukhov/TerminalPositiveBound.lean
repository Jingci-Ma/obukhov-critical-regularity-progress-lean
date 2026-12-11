import Obukhov.TerminalGlue
import Obukhov.ExposureContinuation

/-! Backward Grönwall controls proper positive amplitudes from the terminal
positive coordinate trace, with no hypothesis on the negative trace. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

theorem positive_coord_le_later_of_predecessor_cap {μ T u v C : ℝ}
    (hμ0 : 0 ≤ μ) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) (k : ℕ)
    (hcap : ∀ t ∈ Icc u v, max (Z t k) 0 ≤ C) :
    max (Z u (k+1)) 0 ≤ max (Z v (k+1)) 0 * Real.exp ((v-u)*C) := by
  let Y := fun s => -Z (v-s)
  have hmaps : MapsTo (fun s : ℝ => v-s) (Icc 0 (v-u)) (Icc u v) := by
    intro s hs
    exact ⟨by linarith [hs.2],sub_le_self v hs.1⟩
  have hY (s : ℝ) (hs : s ∈ Icc 0 (v-u)) :
      HasDerivWithinAt Y (F μ (Y s)) (Icc 0 (v-u)) s := by
    have hsz := hmaps hs
    have hz := (hZ (v-s) ⟨hu.trans hsz.1,hsz.2.trans_lt hv⟩).mono
      (fun _ ht => ⟨hu.trans ht.1,ht.2.trans_lt hv⟩ : Icc u v ⊆ Ico 0 T)
    have hd := (hasDerivWithinAt_id s (Icc 0 (v-u))).const_sub v
    have hh := (hz.scomp s hd hmaps).neg
    simpa [Y, Function.comp_def, F_neg_state] using hh
  have hd0 : 0 ≤ v-u := sub_nonneg.mpr huv
  have h := negPart_le_exposure hμ0 hd0 hY k (right_mem_Icc.mpr hd0)
  have hc : ContinuousOn Y (Icc 0 (v-u)) := fun s hs => (hY s hs).continuousWithinAt
  have hcoord : ContinuousOn (fun s => Y s k) (Icc 0 (v-u)) :=
    (coord k).continuous.comp_continuousOn hc
  have hm : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hn : ContinuousOn (fun s => negPart (Y s) k) (Icc 0 (v-u)) :=
    hm.comp_continuousOn (hcoord.neg.prodMk continuousOn_const)
  have hi : negExposure Y k (v-u) ≤ (v-u)*C := by
    have hI := intervalIntegral.integral_mono_on (μ := volume) hd0 (hn.intervalIntegrable_of_Icc hd0)
      intervalIntegrable_const (show ∀ s ∈ Icc 0 (v-u), negPart (Y s) k ≤ C from
        fun s hs => by simpa only [negPart,Y,lp.coeFn_neg,Pi.neg_apply,neg_neg] using hcap _ (hmaps hs))
    simpa only [negExposure,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hI
  have he := h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) (le_max_right _ _))
  simpa only [Y,negPart,lp.coeFn_neg,Pi.neg_apply,neg_neg,sub_sub_cancel,sub_zero] using he

private theorem terminalPositive_head_mono {μ T u v : ℝ} (hμ0 : 0 ≤ μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < T) :
    Z u 0 ≤ Z v 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc u v) : HasDerivWithinAt Z (F μ (Z s)) (Icc u v) s :=
    (hZ s ⟨hu.trans hs.1,hs.2.trans_lt hv⟩).mono
      (fun _ ht => ⟨hu.trans ht.1,ht.2.trans_lt hv⟩)
  have hc : ContinuousOn (fun s => Z s 0) (Icc u v) :=
    (coord 0).continuous.comp_continuousOn (fun s hs => (hd s hs).continuousWithinAt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hc
    (fun s (hs : s ∈ Ioo u v) => (hasDerivWithinAt_coord (hd s (Ioo_subset_Icc_self hs)) 0).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))
    (show IntervalIntegrable (fun s => F μ (Z s) 0) volume u v from by
      have hC : ContinuousOn (fun s => μ*(Z s 1)^2) (Icc u v) :=
        continuousOn_const.mul (((coord 1).continuous.comp_continuousOn
          (fun s hs => (hd s hs).continuousWithinAt)).pow 2)
      simpa only [F_apply,prev_zero,zero_mul,sub_zero] using hC.intervalIntegrable_of_Icc huv)
  have hnn : 0 ≤ ∫ s in u..v, F μ (Z s) 0 :=
    intervalIntegral.integral_nonneg huv (fun s _ => by
      simp only [F_apply,prev_zero,zero_mul,sub_zero]
      exact mul_nonneg hμ0 (sq_nonneg _))
  linarith only [hftc,hnn]

/-- A bounded positive terminal trace implies a bounded positive part of every
proper critical state in a fixed terminal neighborhood. -/
theorem proper_positive_le_of_bounded_terminal_positive {μ T A : ℝ}
    (hμ0 : 0 ≤ μ) (hT : 0 < T) (hA : 0 < A) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) {V : ℕ → ℝ}
    (hV : ∀ k, Tendsto (fun t => Z t k) (𝓝[Ico 0 T] T) (𝓝 (V k)))
    (hVA : ∀ k, max (V k) 0 ≤ A) :
    ∀ k t, t ∈ Ico 0 T → T-t ≤ Real.log 2/(2*A) → max (Z t k) 0 ≤ 2*A := by
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]
    exact right_mem_Icc.mpr hT.le)
  intro k
  induction k with
  | zero =>
    intro u hu _
    have ht : ∀ᶠ v in 𝓝[Ico 0 T] T, v ∈ Ico 0 T := eventually_mem_nhdsWithin
    have hgt : ∀ᶠ v in 𝓝[Ico 0 T] T, u < v :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.2)
    have hh : max (Z u 0) 0 ≤ max (V 0) 0 := by
      apply ge_of_tendsto ((hV 0).max tendsto_const_nhds)
      filter_upwards [ht,hgt] with v hv huv
      exact max_le_max (terminalPositive_head_mono hμ0 hZ hu.1 huv.le hv.2) le_rfl
    exact hh.trans ((hVA 0).trans (by linarith))
  | succ k ih =>
    intro u hu hnear
    have ht : ∀ᶠ v in 𝓝[Ico 0 T] T, v ∈ Ico 0 T := eventually_mem_nhdsWithin
    have hgt : ∀ᶠ v in 𝓝[Ico 0 T] T, u < v :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.2)
    have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num : (0 : ℝ) < 2)
    have hnear' := (le_div_iff₀ (by positivity : 0 < 2*A)).mp hnear
    have hlim : max (Z u (k+1)) 0 ≤ max (V (k+1)) 0 * 2 := by
      apply ge_of_tendsto (((hV (k+1)).max tendsto_const_nhds).mul_const 2)
      filter_upwards [ht,hgt] with v hv huv
      have hh := positive_coord_le_later_of_predecessor_cap hμ0 hZ hu.1 huv.le hv.2 k
        (fun s hs => ih s ⟨hu.1.trans hs.1,hs.2.trans_lt hv.2⟩
          ((sub_le_sub_left hs.1 T).trans hnear))
      have he : Real.exp ((v-u)*(2*A)) ≤ 2 := by
        apply (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
          (sub_le_sub_right hv.2.le u) (by positivity : 0 ≤ 2*A)).trans hnear')).trans_eq hexp
      exact hh.trans (mul_le_mul_of_nonneg_left he (le_max_right _ _))
    rw [mul_comm 2 A]
    exact hlim.trans (mul_le_mul_of_nonneg_right (hVA (k+1)) (by norm_num : (0 : ℝ) ≤ 2))

end Obukhov
