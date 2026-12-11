import Obukhov.Valley

/-!
# Local backward critical solutions and terminal Grönwall

The local critical solution through a prescribed terminal state exists on both
sides of its prescribed time. A nonnegative scalar relative energy which
tends to zero at a finite terminal time and cannot decay faster than linearly
in itself vanishes identically.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace Obukhov

/-- The rescaled vector field is even by quadratic homogeneity. -/
theorem F_neg_state (μ : ℝ) (z : L2) : F μ (-z) = F μ z := by
  simpa using F_smul μ (-1 : ℝ) z

/-- Solve locally backward from an arbitrary terminal critical state. -/
theorem terminal_local_solution_left {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (T : ℝ) (z : L2) :
    ∃ d > (0 : ℝ), ∃ Y : ℝ → L2, Y T = z ∧
      ∀ t ∈ Icc (T - d) T,
        HasDerivWithinAt Y (F μ (Y t)) (Icc (T - d) T) t := by
  obtain ⟨d, hd, U, hU0, hU⟩ := valley_local_solution hμ hμ1 (-z)
  let Y : ℝ → L2 := fun t => -U (T - t)
  have hmaps : MapsTo (fun t : ℝ => T - t) (Icc (T - d) T) (Icc 0 d) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  refine ⟨d, hd, Y, by simp [Y, hU0], fun t ht => ?_⟩
  have hshift : HasDerivWithinAt (fun u : ℝ => T - u) (-1 : ℝ) (Icc (T - d) T) t :=
    (hasDerivWithinAt_id t _).const_sub T
  have hdiffer := ((hU (T - t) (hmaps ht)).scomp t hshift hmaps).neg
  simpa [Y, Function.comp_def, Pi.neg_apply, F_neg_state] using hdiffer


/-- There is a critical solution on a two-sided interval through any prescribed
critical state. In particular, the left solution above can be continued past T
by a local forward solution. -/
theorem terminal_local_solution {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (T : ℝ) (z : L2) :
    ∃ d > (0 : ℝ), ∃ Y : ℝ → L2, Y T = z ∧
      ∀ t ∈ Icc (T - d) (T + d),
        HasDerivWithinAt Y (F μ (Y t)) (Icc (T - d) (T + d)) t := by
  obtain ⟨l, hl, L, hL0, hL⟩ := terminal_local_solution_left hμ hμ1 T z
  obtain ⟨r, hr, R, hR0, hR⟩ := valley_local_solution hμ hμ1 z
  let d := min l r
  have hd : 0 < d := lt_min hl hr
  have hdl : d ≤ l := min_le_left _ _
  have hdr : d ≤ r := min_le_right _ _
  have hleft : T - d ≤ T := by linarith
  have hright : T ≤ T + d := by linarith
  let Y : ℝ → L2 := fun t => if t ≤ T then L t else R (t - T)
  have hYL : EqOn Y L (Icc (T - d) T) :=
    fun t ht => if_pos ht.2
  have hYR : EqOn Y (fun t => R (t - T)) (Icc T (T + d)) := by
    intro t ht
    by_cases he : t ≤ T
    · have heq : t = T := le_antisymm he ht.1
      subst t
      simp [Y, hL0, hR0]
    · simp [Y, he]
  have hsubL : Icc (T - d) T ⊆ Icc (T - l) T := Icc_subset_Icc_left (by linarith)
  have hmaps : MapsTo (fun t : ℝ => t - T) (Icc T (T + d)) (Icc 0 r) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have hYL' (t : ℝ) (ht : t ∈ Icc (T - d) T) :
      HasDerivWithinAt Y (F μ (Y t)) (Icc (T - d) T) t := by
    rw [hYL ht]
    exact ((hL t (hsubL ht)).mono hsubL).congr (fun u hu => hYL hu) (hYL ht)
  have hYR' (t : ℝ) (ht : t ∈ Icc T (T+d)) :
      HasDerivWithinAt Y (F μ (Y t)) (Icc T (T+d)) t := by
    rw [hYR ht]
    have hs : HasDerivWithinAt (fun u : ℝ => u-T) 1 (Icc T (T+d)) t :=
      (hasDerivWithinAt_id t _).sub_const T
    have hh : HasDerivWithinAt (fun u => R (u-T)) (F μ (R (t-T))) (Icc T (T+d)) t := by
      simpa [Function.comp_def] using (hR (t-T) (hmaps ht)).scomp t hs hmaps
    exact hh.congr (fun u hu => hYR hu) (hYR ht)
  refine ⟨d, hd, Y, by simp [Y, hL0], fun t ht => ?_⟩
  rcases lt_trichotomy t T with h | h | h
  · exact (hYL' t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Iio T, isOpen_Iio, h, fun u hu => ⟨hu.2.1, (mem_Iio.mp hu.1).le⟩⟩)
  · subst t
    rw [← Icc_union_Icc_eq_Icc hleft hright]
    exact (hYL' T (right_mem_Icc.2 hleft)).union (hYR' T (left_mem_Icc.2 hright))
  · exact (hYR' t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Ioi T, isOpen_Ioi, h, fun u hu => ⟨(mem_Ioi.mp hu.1).le, hu.2.2⟩⟩)

private lemma backward_compare_on_closed {a b C : ℝ} {W D : ℝ → ℝ}
    (hab : a ≤ b) (hc : ContinuousOn W (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt W (D t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, -C * W t ≤ D t) :
    Real.exp (C * a) * W a ≤ Real.exp (C * b) * W b := by
  let g : ℝ → ℝ := fun t => -(Real.exp (C * t) * W t)
  have hgc : ContinuousOn g (Icc a b) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hc).neg
  have hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g
      (-(Real.exp (C * t) * C * W t + Real.exp (C * t) * D t)) (Ici t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (C * s)) (Real.exp (C * t) * C) t := by
      simpa using ((hasDerivAt_id t).const_mul C).exp
    exact (h1.hasDerivWithinAt.mul (hd t ht)).neg
  have hh := image_le_of_deriv_right_le_deriv_boundary hgc hg'
    (B := fun _ => g a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (by
      intro t ht
      have h := mul_nonneg (Real.exp_pos (C * t)).le
        (show 0 ≤ C * W t + D t by linarith [hle t ht])
      nlinarith only [h])
    (right_mem_Icc.2 hab)
  dsimp [g] at hh
  linarith

/-- Backward Grönwall on a half-open interval, requiring only a left limit at the
terminal time (with no derivative or chosen function value there). -/
theorem terminal_backward_gronwall {s T C : ℝ} {W D : ℝ → ℝ}
    (hd : ∀ t ∈ Ico s T, HasDerivWithinAt W (D t) (Ico s T) t)
    (hn : ∀ t ∈ Ico s T, 0 ≤ W t)
    (hle : ∀ t ∈ Ico s T, -C * W t ≤ D t)
    (hlim : Tendsto W (𝓝[<] T) (𝓝 0)) :
    ∀ t ∈ Ico s T, W t = 0 := by
  intro t ht
  have haux (b : ℝ) (htb : t ≤ b) (hb : b < T) :
      Real.exp (C * t) * W t ≤ Real.exp (C * b) * W b := by
    have sub : Icc t b ⊆ Ico s T := fun u hu => ⟨ht.1.trans hu.1, hu.2.trans_lt hb⟩
    have hpre : ContinuousOn W (Ico s T) := fun u hu => (hd u hu).continuousWithinAt
    have hc : ContinuousOn W (Icc t b) := hpre.mono sub
    refine backward_compare_on_closed (C := C) (W := W) (D := D) htb hc (fun u hu => ?_)
      (fun u hu => hle u (sub (Ico_subset_Icc_self hu)))
    exact ((hd u (sub (Ico_subset_Icc_self hu))).mono sub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)
  have hev : ∀ᶠ b in 𝓝[<] T, Real.exp (C * t) * W t ≤ Real.exp (C * b) * W b := by
    have h₁ : ∀ᶠ b in 𝓝[<] T, t < b :=
      (eventually_gt_nhds ht.2).filter_mono nhdsWithin_le_nhds
    have h₂ : ∀ᶠ b in 𝓝[<] T, b < T := self_mem_nhdsWithin
    filter_upwards [h₁, h₂] with b htb hb
    exact haux b htb.le hb
  have hE : Tendsto (fun b : ℝ => Real.exp (C * b)) (𝓝[<] T) (𝓝 (Real.exp (C * T))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt
  have hg : Tendsto (fun b => Real.exp (C * b) * W b) (𝓝[<] T) (𝓝 0) := by
    simpa only [mul_zero] using hE.mul hlim
  have hz := ge_of_tendsto hg hev
  have hwt : W t ≤ 0 := nonpos_of_mul_nonpos_right hz (Real.exp_pos _)
  exact hwt.antisymm (hn t ht)

end Obukhov
