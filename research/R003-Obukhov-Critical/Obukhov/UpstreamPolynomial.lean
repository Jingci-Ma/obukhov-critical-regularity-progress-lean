import Obukhov.UpstreamLogToll

open Set MeasureTheory
open scoped Interval
namespace Obukhov

private theorem poly_restrict {l a c b : ℝ} {f : ℝ → ℝ}
    (hla : l ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Icc l b)) (hn : ∀ t ∈ Icc l b, 0 ≤ f t) :
    (∫ t in a..c, f t) ≤ ∫ t in l..b, f t :=
  intervalIntegral.integral_mono_interval hla hac hcb
    (ae_restrict_mem measurableSet_Ioc |>.mono (fun t ht => hn t ⟨ht.1.le, ht.2⟩))
    (hf.intervalIntegrable_of_Icc (hla.trans (hac.trans hcb)))

private theorem poly_select {a b K : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hK : (∫ t in a..b, f t) ≤ K) :
    ∃ t ∈ Icc a b, f t ≤ K/(b-a) := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a b).Nonempty from ⟨a,left_mem_Icc.mpr hab.le⟩) hc
  have hh := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ => f t) volume a b)
    (hc.intervalIntegrable_of_Icc hab.le) (fun u hu => hm hu)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
  exact ⟨t,ht,(le_div_iff₀ (sub_pos.mpr hab)).2 (hh.trans hK)⟩

/-- Weighted Cauchy for a strictly positive continuous weight. -/
theorem integral_abs_sq_le_weighted {a b : ℝ} {y w : ℝ → ℝ}
    (hab : a ≤ b) (hy : ContinuousOn y (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < w t) :
    (∫ t in a..b, |y t|)^2 ≤
      (∫ t in a..b, w t) * ∫ t in a..b, y t ^ 2 / w t := by
  rcases hab.eq_or_lt with h | h
  · subst b; simp
  let Y := ∫ t in a..b, |y t|
  let W := ∫ t in a..b, w t
  let P := ∫ t in a..b, y t ^ 2 / w t
  have hW : 0 < W := intervalIntegral.integral_pos h hw
    (fun t ht => (hp t ⟨ht.1.le, ht.2⟩).le)
    ⟨a, ⟨le_rfl,h.le⟩, hp a ⟨le_rfl,h.le⟩⟩
  let k := Y / W
  have h1 : IntervalIntegrable (fun t => y t ^ 2 / w t) volume a b :=
    ((hy.pow 2).div hw (fun t ht => (hp t ht).ne')).intervalIntegrable_of_Icc h.le
  have h2 := ((continuousOn_const (c := 2*k)).mul hy.abs).intervalIntegrable_of_Icc (μ := volume) h.le
  have h3 := ((continuousOn_const (c := k^2)).mul hw).intervalIntegrable_of_Icc (μ := volume) h.le
  have hn := intervalIntegral.integral_nonneg (μ := volume) h.le
    (f := fun t => y t ^ 2 / w t - (2*k) * |y t| + k^2 * w t) (fun t ht => by
      have he : y t ^ 2 / w t - (2*k) * |y t| + k^2 * w t =
          (|y t| - k * w t)^2 / w t := by
        field_simp [(hp t ht).ne']
        nlinarith only [sq_abs (y t)]
      change 0 ≤ y t ^ 2 / w t - (2*k) * |y t| + k^2 * w t
      rw [he]
      exact div_nonneg (sq_nonneg _) (hp t ht).le)
  change 0 ≤ ∫ t in a..b, y t ^ 2 / w t - (2*k) * |y t| + k^2 * w t at hn
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
  change 0 ≤ P - (2*k)*Y + k^2*W at hn
  have he : (P - (2*k)*Y + k^2*W)*W = P*W-Y^2 := by
    dsimp [k]
    field_simp [hW.ne']
    ring
  change Y^2 ≤ W*P
  nlinarith only [mul_nonneg hn hW.le, he]

/-- Interior shell exposure inherits a polynomial, rather than exponential,
budget from its predecessor and second predecessor on a larger interval. -/
theorem upstream_polynomial_margins {l a c b μ δ : ℝ} {v older y : ℝ → ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hac : a ≤ c)
    (hla : δ ≤ a-l) (hcb : δ ≤ b-c)
    (hv : ContinuousOn v (Icc l b)) (ho : ContinuousOn older (Icc l b))
    (hy : ContinuousOn y (Icc l b))
    (hd : ∀ t ∈ Ioo l b, HasDerivAt v (μ * y t ^ 2 - older t * v t) t) :
    (∫ t in a..c, |y t|)^2 ≤
      (∫ t in l..b, |v t|) * (1+(c-a)/δ) *
      (2*Real.log 2 + ∫ t in l..b, |older t|) / μ := by
  let E := ∫ t in l..b, |v t|
  let B := 2*Real.log 2 + ∫ t in l..b, |older t|
  have hla' : l < a := by linarith
  have hcb' : c < b := by linarith
  have hlb : l ≤ b := hla'.le.trans (hac.trans hcb'.le)
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hlb (fun _ _ => abs_nonneg _)
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    (intervalIntegral.integral_nonneg hlb (fun _ _ => abs_nonneg _))
  obtain ⟨s, hs, hsE⟩ := poly_select hla' (hv.abs.mono (Icc_subset_Icc le_rfl (hac.trans hcb'.le)))
    (poly_restrict le_rfl hla'.le (hac.trans hcb'.le) hv.abs (fun _ _ => abs_nonneg _))
  obtain ⟨t, ht, htE⟩ := poly_select hcb' (hv.abs.mono (Icc_subset_Icc (hla'.le.trans hac) le_rfl))
    (poly_restrict (hla'.le.trans hac) hcb'.le le_rfl hv.abs (fun _ _ => abs_nonneg _))
  have hsE' : |v s| ≤ E/δ :=
    hsE.trans (div_le_div_of_nonneg_left hE hδ hla)
  have htE' : |v t| ≤ E/δ :=
    htE.trans (div_le_div_of_nonneg_left hE hδ hcb)
  have hst : s ≤ t := hs.2.trans (hac.trans ht.1)
  have hsub := Icc_subset_Icc hs.1 ht.2
  have hsub' := Icc_subset_Icc hla'.le hcb'.le
  have hεbound (ε : ℝ) (hε : 0 < ε) (he : E/δ ≤ ε) :
      (∫ u in a..c, |y u|)^2 ≤ (E+(c-a)*ε)*B/μ := by
    have hl (x : ℝ) (hx : x ≤ ε) : Real.log (1 + max x 0 / ε) ≤ Real.log 2 := by
      have hh := div_le_one_of_le₀ (max_le hx hε.le) hε.le
      exact Real.log_le_log (by have := div_nonneg (le_max_right x 0) hε.le; linarith) (by linarith)
    have hL := upstream_log_toll hst hε (hv.mono hsub) (ho.mono hsub) (hy.mono hsub)
      (fun u hu => hd u ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩)
    have hB' := poly_restrict hs.1 hst ht.2 ho.abs (fun _ _ => abs_nonneg _)
    have hP : μ * (∫ u in s..t, y u ^ 2 / (|v u| + ε)) ≤ B := by
      dsimp [B]
      linarith only [hL, hB', hl (-v s) ((neg_le_abs _).trans (hsE'.trans he)),
        hl (v t) ((le_abs_self _).trans (htE'.trans he))]
    have hd0 (u : ℝ) : 0 < |v u| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    have hW := hv.abs.add (continuousOn_const (c := ε))
    have hPc := ((hy.pow 2).div hW (fun u _ => (hd0 u).ne')).mono hsub
    have hP' := poly_restrict hs.2 hac ht.1 hPc (fun u _ => div_nonneg (sq_nonneg _) (hd0 u).le)
    have hPa : (∫ u in a..c, y u ^ 2 / (|v u| + ε)) ≤ B/μ := by
      apply (le_div_iff₀ hμ).2
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hP' hμ.le).trans hP
    have hWa : (∫ u in a..c, |v u| + ε) ≤ E+(c-a)*ε := by
      rw [intervalIntegral.integral_add ((hv.abs.mono hsub').intervalIntegrable_of_Icc hac)
        (continuous_const.intervalIntegrable a c), intervalIntegral.integral_const, smul_eq_mul]
      exact add_le_add_right (poly_restrict hla'.le hac hcb'.le hv.abs (fun _ _ => abs_nonneg _)) _
    have hWa0 : 0 ≤ ∫ u in a..c, |v u|+ε :=
      intervalIntegral.integral_nonneg hac (fun u _ => (hd0 u).le)
    calc
      _ ≤ (∫ u in a..c, |v u| + ε) * ∫ u in a..c, y u ^ 2 / (|v u| + ε) :=
        integral_abs_sq_le_weighted hac (hy.mono hsub') (hW.mono hsub') (fun u _ => hd0 u)
      _ ≤ (E+(c-a)*ε)*(B/μ) :=
        mul_le_mul hWa hPa (intervalIntegral.integral_nonneg hac
          (fun u _ => div_nonneg (sq_nonneg _) (hd0 u).le))
          (hWa0.trans hWa)
      _ = _ := (mul_div_assoc ..).symm
  change _ ≤ E * (1+(c-a)/δ) * B / μ
  have he0 : 0 ≤ E/δ := div_nonneg hE hδ.le
  rcases he0.eq_or_lt with hz | hpos
  · have hEz : E = 0 := (div_eq_zero_iff.mp hz.symm).resolve_right hδ.ne'
    rw [hEz, zero_mul, zero_mul, zero_div]
    by_contra! hn
    let q := (∫ u in a..c, |y u|)^2
    have hq : 0 < q := hn
    let M := (c-a)*B/μ
    have hM : 0 ≤ M := div_nonneg (mul_nonneg (sub_nonneg.mpr hac) hB) hμ.le
    let ε := q / (M+1)
    have hε : 0 < ε := div_pos hq (by linarith)
    have h := hεbound ε hε (hz ▸ hε.le)
    rw [hEz, zero_add, show (c-a)*ε*B/μ = ε*M by dsimp [M]; ring] at h
    have hlt : ε*M < q := by
      dsimp [ε]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by linarith : 0 < M+1)).2 (by linarith)
    exact (not_lt_of_ge h) hlt
  · convert hεbound (E/δ) hpos le_rfl using 1
    ring

/-- The absolute time-integrated amplitude of an Obukhov shell has
a polynomial upstream cost on any properly margined window. -/
theorem obukhov_upstream_polynomial_margins {μ T l a c b δ : ℝ} {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z) (hμ : 0 < μ) (hδ : 0 < δ) (hl : 0 ≤ l)
    (hac : a ≤ c) (hla : δ ≤ a-l) (hcb : δ ≤ b-c) (hb : b < T) (k : ℕ) :
    (∫ t in a..c, |Z t (k+2)|)^2 ≤
      (∫ t in l..b, |Z t (k+1)|) * (1+(c-a)/δ) *
      (2*Real.log 2 + ∫ t in l..b, |Z t k|) / μ := by
  have hD (t : ℝ) (ht : t ∈ Icc l b) :=
    (hZ t ⟨hl.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc l b ⊆ Ico 0 T from fun _ ht => ⟨hl.trans ht.1,ht.2.trans_lt hb⟩)
  have hc : ContinuousOn Z (Icc l b) := fun t ht => (hD t ht).continuousWithinAt
  have hz (j : ℕ) : ContinuousOn (fun t => Z t j) (Icc l b) :=
    (coord j).continuous.comp_continuousOn hc
  exact upstream_polynomial_margins hμ hδ hac hla hcb (hz (k+1)) (hz k) (hz (k+2))
    (fun t ht => by
      have he := ((hasDerivWithinAt_coord (hD t (Ioo_subset_Icc_self ht)) (k+1)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      simpa only [F_apply,prev_succ] using he)

end Obukhov
