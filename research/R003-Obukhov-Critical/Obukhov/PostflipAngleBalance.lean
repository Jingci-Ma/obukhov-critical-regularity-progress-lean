import Obukhov.Exposure

/-!
# Exact angular budget after a shell flips

The already known estimate `tip_exposure` charges a worst-case older-wake
integral and discards the successor leak. Here the signed terms and the
measured angle at either endpoint are retained.
-/

open Set Filter MeasureTheory
open scoped Real Topology
noncomputable section
namespace Obukhov

/-- Coupling coefficient of the wake and the tip. -/
def postflipMix (r y x : ℝ) : ℝ := (r*y*x)/(y^2+(r*x)^2)

/-- Nonnegative successor angular charge in the positive-wake quadrant. -/
def postflipLeak (μ r y x w : ℝ) : ℝ := (r*μ*y*w^2)/(y^2+(r*x)^2)

/-- Angular chart, continuously completed at a zero tip if the wake is positive. -/
def postflipAngle (r y x : ℝ) : ℝ :=
  if 0 < x then Real.arctan (y/(r*x)) else π/2

private lemma postflipAngle_alt {r y x : ℝ} (hr : 0 < r) (hy : 0 < y) (hx : 0 ≤ x) :
    postflipAngle r y x = π/2 - Real.arctan (r*x/y) := by
  by_cases h : 0 < x
  · rw [postflipAngle,if_pos h,← Real.arctan_inv_of_pos (div_pos (mul_pos hr h) hy),inv_div]
  · have hz : x=0 := le_antisymm (not_lt.mp h) hx
    simp [postflipAngle,hz]

private lemma postflip_angle_algebra {μ r y x d w : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hs : r^2 = μ) :
    1/(1+(y/(r*x))^2) *
      (((μ*x^2-d*y)*(r*x)-y*(r*(-(μ*w^2)-y*x)))/(r*x)^2) =
    r*x-postflipMix r y x*d+postflipLeak μ r y x w := by
  have hden : 0 < y^2+(r*x)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hq : 0 < 1+(y/(r*x))^2 := by positivity
  rw [← hs]
  unfold postflipMix postflipLeak
  field_simp [hr.ne',hx.ne',hden.ne',hq.ne']
  ring

/-- Exact angular derivative: the signed older term can cool or heat the
window; the successor-square term has positive angular sign after the flip. -/
theorem postflip_angle_deriv {μ : ℝ} (hμ : 0 < μ) {x y D w : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : 0 < x t)
    (hy : HasDerivWithinAt y (μ*x t^2-D t*y t) s t)
    (hxd : HasDerivWithinAt x (-(μ*w t^2)-y t*x t) s t) :
    HasDerivWithinAt (fun u => Real.arctan (y u/(Real.sqrt μ*x u)))
      (Real.sqrt μ*x t-postflipMix (Real.sqrt μ) (y t) (x t)*D t+
        postflipLeak μ (Real.sqrt μ) (y t) (x t) (w t)) s t := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have hd := (Real.hasDerivAt_arctan (y t/(r*x t))).comp_hasDerivWithinAt t
    (hy.div (hxd.const_mul r) (mul_pos hr hx).ne')
  rw [postflip_angle_algebra hr hx (Real.sq_sqrt hμ.le)] at hd
  exact hd

private lemma postflip_angle_continuousOn {r a b : ℝ} (hr : 0 < r)
    {x y : ℝ → ℝ} (hX : ContinuousOn x (Icc a b)) (hY : ContinuousOn y (Icc a b))
    (hx : ∀ t ∈ Icc a b, 0 ≤ x t)
    (hnz : ∀ t ∈ Icc a b, 0 < x t ∨ 0 < y t) :
    ContinuousOn (fun u => postflipAngle r (y u) (x u)) (Icc a b) := by
  intro t ht
  rcases hnz t ht with h | h
  · have hq : ContinuousWithinAt (fun u => Real.arctan (y u/(r*x u))) (Icc a b) t :=
      Real.continuous_arctan.continuousAt.comp_continuousWithinAt
        ((hY t ht).div ((hX t ht).const_mul r) (mul_pos hr h).ne')
    have h₁ : ∀ᶠ u in 𝓝[Icc a b] t, 0 < x u :=
      (hX t ht).eventually (eventually_gt_nhds h)
    refine hq.congr_of_eventuallyEq_of_mem (h₁.mono ?_) ht
    intro u hu
    simp [postflipAngle,hu]
  · have hq : ContinuousWithinAt (fun u => π/2-Real.arctan (r*x u/y u)) (Icc a b) t :=
      continuousWithinAt_const.sub (Real.continuous_arctan.continuousAt.comp_continuousWithinAt
        (((hX t ht).const_mul r).div (hY t ht) h.ne'))
    have hy : ∀ᶠ u in 𝓝[Icc a b] t, 0 < y u :=
      (hY t ht).eventually (eventually_gt_nhds h)
    have hm : ∀ᶠ u in 𝓝[Icc a b] t, u ∈ Icc a b := self_mem_nhdsWithin
    have heq : ∀ᶠ u in 𝓝[Icc a b] t, π/2-Real.arctan (r*x u/y u) =
        postflipAngle r (y u) (x u) := by
      filter_upwards [hy,hm] with u hu ht'
      exact (postflipAngle_alt hr hu (hx u ht')).symm
    exact hq.congr_of_eventuallyEq_of_mem (heq.mono (fun _ h => h.symm)) ht

/-- Exact integrated angular balance across a post-flip window. The tip may
vanish at the final endpoint, provided the wake is then positive. -/
theorem postflip_angle_balance_scalar {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {x y D w : ℝ → ℝ}
    (hX : ContinuousOn x (Icc a b)) (hY : ContinuousOn y (Icc a b))
    (hD : ContinuousOn D (Icc a b)) (hW : ContinuousOn w (Icc a b))
    (hx : ∀ t ∈ Icc a b, 0 ≤ x t) (hpos : ∀ t ∈ Ico a b, 0 < x t)
    (hne : ∀ t ∈ Icc a b, 0 < x t ∨ 0 < y t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (μ*x t^2-D t*y t) (Icc a b) t)
    (hxd : ∀ t ∈ Icc a b, HasDerivWithinAt x (-(μ*w t^2)-y t*x t) (Icc a b) t) :
    let r := Real.sqrt μ
    r*(∫ t in a..b, x t) + (∫ t in a..b, (postflipLeak μ r (y t) (x t) (w t) -
      postflipMix r (y t) (x t)*D t)) =
      postflipAngle r (y b) (x b)-postflipAngle r (y a) (x a) := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  let f := fun t => postflipAngle r (y t) (x t)
  let L := fun t => postflipLeak μ r (y t) (x t) (w t)-postflipMix r (y t) (x t)*D t
  have hfc := postflip_angle_continuousOn hr hX hY hx hne
  have hden (t : ℝ) (ht : t ∈ Icc a b) : 0 < y t ^ 2+(r*x t)^2 := by
    rcases hne t ht with h | h
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hr h))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)
  have hdc : ContinuousOn (fun t => y t^2+(r*x t)^2) (Icc a b) :=
    (hY.pow 2).add ((continuousOn_const.mul hX).pow 2)
  have hcMix : ContinuousOn (fun t => postflipMix r (y t) (x t)) (Icc a b) :=
    ((continuousOn_const.mul hY).mul hX).div hdc (fun t ht => (hden t ht).ne')
  have hcLeak : ContinuousOn (fun t => postflipLeak μ r (y t) (x t) (w t)) (Icc a b) :=
    ((continuousOn_const.mul hY).mul (hW.pow 2)).div hdc (fun t ht => (hden t ht).ne')
  have hLc : ContinuousOn L (Icc a b) := hcLeak.sub (hcMix.mul hD)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (show ContinuousOn f (Icc a b) from hfc)
    (f' := fun t => r*x t+L t) (fun t ht => by
      have ht' : t ∈ Ico a b := ⟨ht.1.le,ht.2⟩
      have hd := postflip_angle_deriv hμ (hpos t ht') (hy t (Ioo_subset_Icc_self ht))
        (hxd t (Ioo_subset_Icc_self ht))
      have hd' := hd.mono (Ico_subset_Icc_self : Ico a b ⊆ Icc a b)
      have heq (u : ℝ) (hu : u ∈ Ico a b) :
          f u = Real.arctan (y u/(r*x u)) := by simp [f,postflipAngle,hpos u hu]
      have hf := hd'.congr heq (heq t ht')
      have hm : Ico a b ∈ 𝓝[>] t := mem_nhdsWithin.2
        ⟨Iio b,isOpen_Iio,ht.2,fun u hu => ⟨ht.1.le.trans (mem_Ioi.mp hu.2).le,hu.1⟩⟩
      convert hf.mono_of_mem_nhdsWithin hm using 1
      dsimp [L,r]
      ring)
    (((show ContinuousOn (fun t => r*x t) (Icc a b) from continuousOn_const.mul hX).add hLc).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_add ((show ContinuousOn (fun t => r*x t) (Icc a b) from continuousOn_const.mul hX).intervalIntegrable_of_Icc hab)
    (hLc.intervalIntegrable_of_Icc hab),intervalIntegral.integral_const_mul] at hInt
  exact hInt

/-- The signed older term and the successor leakage, as a shell functional. -/
def postflipShellCharge (μ : ℝ) (z : L2) (k : ℕ) : ℝ :=
  postflipLeak μ (Real.sqrt μ) (z k) (-(z (k+1))) (z (k+2)) -
    postflipMix (Real.sqrt μ) (z k) (-(z (k+1)))*prev z k

/-- Shell form of the exact balance, valid through a successor's first flip
when the previous wake is positive there. -/
theorem postflip_angle_balance {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (hx : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+1)))
    (hpos : ∀ t ∈ Ico a b, 0 < -(Z t (k+1)))
    (hne : ∀ t ∈ Icc a b, 0 < -(Z t (k+1)) ∨ 0 < Z t k) :
    let r := Real.sqrt μ
    r*(∫ t in a..b, -(Z t (k+1))) + (∫ t in a..b, postflipShellCharge μ (Z t) k) =
      postflipAngle r (Z b k) (-(Z b (k+1)))-postflipAngle r (Z a k) (-(Z a (k+1))) := by
  have hc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have hcD : ContinuousOn (fun t => prev (Z t) k) (Icc a b) := by
    cases k with
    | zero => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc a b))
    | succ k => simpa using (coord k).continuous.comp_continuousOn hc
  refine postflip_angle_balance_scalar hμ hab
    (((coord (k+1)).continuous.comp_continuousOn hc).neg)
    ((coord k).continuous.comp_continuousOn hc) hcD
    ((coord (k+2)).continuous.comp_continuousOn hc) hx hpos hne ?_ ?_
  · intro t ht
    have h := hasDerivWithinAt_coord (hZ t ht) k
    convert h using 1
    rw [F_apply]
    ring
  · intro t ht
    have h := (hasDerivWithinAt_coord (hZ t ht) (k+1)).neg
    convert h using 1
    simp only [F_apply,prev_succ]
    ring

/-- The exact successor growth factor retains both the endpoint angle and the
signed correction. It can be applied up to the next flip without an arbitrary
π/2 reset when the wake has already become positive. -/
theorem postflip_ignition_growth {μ a b : ℝ} (hμ : 0 < μ) (hab : a ≤ b)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (hx : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+1)))
    (hpos : ∀ t ∈ Ico a b, 0 < -(Z t (k+1)))
    (hne : ∀ t ∈ Icc a b, 0 < -(Z t (k+1)) ∨ 0 < Z t k) :
    let r := Real.sqrt μ
    let A := postflipAngle r (Z b k) (-(Z b (k+1))) -
      postflipAngle r (Z a k) (-(Z a (k+1)));
    -(Z b (k+2)) ≤ -(Z a (k+2)) * Real.exp ((A -
      (∫ t in a..b, postflipShellCharge μ (Z t) k)) / r) := by
  let r := Real.sqrt μ
  have hr : 0 < r := Real.sqrt_pos.mpr hμ
  have heq := postflip_angle_balance hμ hab hZ k hx hpos hne
  dsimp only at heq
  have hI : (∫ t in a..b, -(Z t (k+1))) =
      ((postflipAngle r (Z b k) (-(Z b (k+1))) -
        postflipAngle r (Z a k) (-(Z a (k+1))) -
        (∫ t in a..b, postflipShellCharge μ (Z t) k)) / r) := by
    apply (eq_div_iff hr.ne').2
    dsimp [r]
    linarith only [heq]
  simpa only [hI] using ahead_le hμ.le hab hZ k

/-- A nonpositive older shell charges only cooling, in addition to the
always-nonnegative successor leak. -/
theorem postflipShellCharge_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (z : L2) (k : ℕ)
    (hy : 0 ≤ z k) (hx : 0 ≤ -(z (k+1))) (hD : prev z k ≤ 0) :
    0 ≤ postflipShellCharge μ z k := by
  have hL : 0 ≤ postflipLeak μ (Real.sqrt μ) (z k) (-(z (k+1))) (z (k+2)) := by
    unfold postflipLeak
    positivity
  have hM : 0 ≤ postflipMix (Real.sqrt μ) (z k) (-(z (k+1))) := by
    unfold postflipMix
    positivity
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hM hD).trans hL)

/-- A nonnegative wake becomes strictly positive at the end of any
nondegenerate window with a strictly negative tip in its interior. -/
theorem postflip_wake_pos_scalar {μ a b : ℝ} (hμ : 0 < μ) (hab : a < b)
    {x y D : ℝ → ℝ} (hX : ContinuousOn x (Icc a b))
    (hD : Continuous D) (hYa : 0 ≤ y a)
    (hpos : ∀ t ∈ Ioo a b, 0 < x t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (μ*x t^2-D t*y t) (Icc a b) t) :
    0 < y b := by
  let B := fun t => ∫ u in a..t, D u
  let f := fun t => Real.exp (B t) * y t
  let g := fun t => Real.exp (B t) * (μ*x t^2)
  have hB : ∀ t, HasDerivAt B (D t) t := fun t =>
    (hD.integral_hasStrictDerivAt a t).hasDerivAt
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun t => (hB t).continuousAt
  have hExp := (Real.continuous_exp.comp hBc).continuousOn (s := Icc a b)
  have hYc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hf : ContinuousOn f (Icc a b) := hExp.mul hYc
  have hg : ContinuousOn g (Icc a b) := hExp.mul (continuousOn_const.mul (hX.pow 2))
  have hfd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivWithinAt f (g t) (Ioi t) t := by
    have h := ((hB t).exp.hasDerivWithinAt.mul (hy t (Ioo_subset_Icc_self ht)))
    have hh := h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨ht.1.le,ht.2⟩)
    convert hh using 1
    dsimp [g]
    ring
  have hint : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have hbal := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab.le hf hfd hint
  have hI : 0 < ∫ t in a..b, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun u hu => mul_pos (Real.exp_pos _) (mul_pos hμ (sq_pos_of_pos (hpos u hu)))) hab
  have hfa : 0 ≤ f a := mul_nonneg (Real.exp_pos _).le hYa
  have hfb : 0 < f b := by linarith only [hbal,hI,hfa]
  change 0 < Real.exp (B b) * y b at hfb
  exact pos_of_mul_pos_right hfb (Real.exp_pos _).le

/-- At a finite first stop of a negative tip, positivity of the wake at that
endpoint is automatic if it was nonnegative at the beginning. -/
theorem postflip_wake_pos_at_stop {μ a b : ℝ} (hμ : 0 < μ) (hab : a < b)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (hYa : 0 ≤ Z a k) (hpos : ∀ t ∈ Ioo a b, 0 < -(Z t (k+1))) :
    0 < Z b k := by
  have hc : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  let U := clampPath hab.le Z
  have hUc : Continuous U := continuous_clampPath hab.le hc
  have he (t : ℝ) (ht : t ∈ Icc a b) : U t = Z t := clampPath_of_mem hab.le Z ht
  refine postflip_wake_pos_scalar hμ hab
    (x := fun t => -(Z t (k+1))) (y := fun t => Z t k) (D := fun t => prev (U t) k)
    (((coord (k+1)).continuous.comp_continuousOn hc).neg)
    (continuous_prev_comp hUc k) hYa hpos ?_
  intro t ht
  change HasDerivWithinAt (fun u => Z u k)
    (μ*(-(Z t (k+1)))^2-prev (U t) k*Z t k) (Icc a b) t
  rw [he t ht]
  have h := hasDerivWithinAt_coord (hZ t ht) k
  convert h using 1
  simp only [F_apply,neg_sq]

/-- Successor-stop form with no nonvanishing-pair assumption: a nonnegative
wake and a negative open tip give the full budget at its first zero. -/
theorem postflip_angle_balance_at_stop {μ a b : ℝ} (hμ : 0 < μ) (hab : a < b)
    {Z : ℝ → L2} (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t)
    (k : ℕ) (hYa : 0 ≤ Z a k) (hpos : ∀ t ∈ Ico a b, 0 < -(Z t (k+1)))
    (hstop : Z b (k+1)=0) :
    Real.sqrt μ*(∫ t in a..b, -(Z t (k+1))) + (∫ t in a..b, postflipShellCharge μ (Z t) k) =
      π/2 - postflipAngle (Real.sqrt μ) (Z a k) (-(Z a (k+1))) := by
  have hW : 0 < Z b k := postflip_wake_pos_at_stop hμ hab hZ k hYa
    (fun t ht => hpos t ⟨ht.1.le,ht.2⟩)
  have hx : ∀ t ∈ Icc a b, 0 ≤ -(Z t (k+1)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · simp [hstop]
    · exact (hpos t ⟨ht.1,h⟩).le
  have hne : ∀ t ∈ Icc a b, 0 < -(Z t (k+1)) ∨ 0 < Z t k := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · exact Or.inr hW
    · exact Or.inl (hpos t ⟨ht.1,h⟩)
  have h := postflip_angle_balance hμ hab.le hZ k hx hpos hne
  simpa [postflipAngle,hstop] using h

end Obukhov
