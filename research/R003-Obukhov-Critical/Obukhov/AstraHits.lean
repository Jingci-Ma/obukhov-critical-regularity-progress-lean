import Obukhov.ExposureContinuation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Obukhov.Astra

/-- Discard the first two physical indices to make every predecessor comparison uniform. -/
def X (Z : ℝ → L2) (k : ℕ) (t : ℝ) : ℝ := -(Z t (k+2))

variable {μ T : ℝ} {Z : ℝ → L2}
theorem restrict (hZ : IsPreterminalSolution μ T Z) {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) :
    ∀ t ∈ Icc a b, HasDerivWithinAt Z (F μ (Z t)) (Icc a b) t :=
  fun t ht => (hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
    (fun _ hu => ⟨ha.trans hu.1,hu.2.trans_lt hb⟩)

theorem X_cont (hZ : IsPreterminalSolution μ T Z) {a b : ℝ} (ha : 0 ≤ a) (hb : b < T)
    (k : ℕ) : ContinuousOn (X Z k) (Icc a b) :=
  ((coord (k+2)).continuous.comp_continuousOn
    (show ContinuousOn Z (Icc a b) from fun t ht => (restrict hZ ha hb t ht).continuousWithinAt)).neg

theorem X_der (hZ : IsPreterminalSolution μ T Z) {t : ℝ} (ht : t ∈ Ioo 0 T) (k : ℕ) :
    HasDerivAt (X Z (k+1)) (X Z k t * X Z (k+1) t - μ*(X Z (k+2) t)^2) t := by
  have hh := ((hasDerivWithinAt_coord (hZ t ⟨ht.1.le,ht.2⟩) (k+3)).neg).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)
  convert hh using 1
  simp only [X,F_apply,prev_succ,neg_sq,neg_mul_neg,neg_sub]

theorem X_amp (hμ : 0 ≤ μ) (hZ : IsPreterminalSolution μ T Z) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) :
    X Z (k+1) b ≤ X Z (k+1) a * Real.exp (∫ t in a..b, X Z k t) :=
  ahead_le hμ hab (restrict hZ ha hb) (k+1)

theorem backward_pos (hμ : 0 ≤ μ) (hZ : IsPreterminalSolution μ T Z) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) (h : 0 < X Z k b) :
    0 < X Z k a :=
  pos_of_mul_pos_left (h.trans_le (ahead_le hμ hab (restrict hZ ha hb) k))
    (Real.exp_pos _).le

theorem forward_nonpos (hμ : 0 ≤ μ) (hZ : IsPreterminalSolution μ T Z) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (k : ℕ) (h : X Z k a ≤ 0) :
    X Z k b ≤ 0 :=
  le_of_not_gt fun hp => (not_lt_of_ge h) (backward_pos hμ hZ ha hab hb k hp)

/-- This compact first-hit argument and the left derivative below follow the
corresponding private lemmas in ActualPairFirstCrossing. -/
theorem first {f : ℝ → ℝ} {s u L : ℝ}
    (hsu : s ≤ u) (hc : ContinuousOn f (Icc s u)) (hs : f s < L) (hu : L < f u) :
    ∃ r ∈ Ioo s u, f r = L ∧ ∀ t ∈ Ico s r, f t < L := by
  let K := Icc s u ∩ f ⁻¹' ({L} : Set ℝ)
  have hK0 : K.Nonempty := intermediate_value_Icc hsu hc ⟨hs.le,hu.le⟩
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨r,hr,hmin⟩ := hKc.exists_isLeast hK0
  have heq : f r = L := hr.2
  have hrs : s < r := hr.1.1.lt_of_ne (fun e => hs.ne (e ▸ heq))
  have hru : r < u := hr.1.2.lt_of_ne (fun e => hu.ne (e ▸ heq).symm)
  refine ⟨r,⟨hrs,hru⟩,heq,fun t ht => ?_⟩
  by_contra! ht'
  have htu := ht.2.le.trans hr.1.2
  obtain ⟨q,hq,hqe⟩ := intermediate_value_Icc ht.1
    (hc.mono (Icc_subset_Icc_right htu)) ⟨hs.le,ht'⟩
  have hqK : q ∈ K := ⟨⟨hq.1,hq.2.trans htu⟩,hqe⟩
  exact (not_lt_of_ge (hmin hqK)) (hq.2.trans_lt ht.2)

theorem left_slope {f : ℝ → ℝ} {s r d : ℝ}
    (hs : s < r) (hd : HasDerivAt f d r) (hmax : IsMaxOn f (Icc s r) r) : 0 ≤ d := by
  have hv : s-r ∈ posTangentConeAt (Icc s r) r :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc hs.le])
  have h := hmax.localize.hasFDerivWithinAt_nonpos
    hd.hasFDerivAt.hasFDerivWithinAt hv
  change (s-r)*d ≤ 0 at h
  exact nonneg_of_mul_nonpos_right h (sub_neg.mpr hs)

structure Hit (T : ℝ) (f : ℝ → ℝ) (L t : ℝ) : Prop where
  time : t ∈ Ioo 0 T
  eqn : f t = L
  before : ∀ u ∈ Ico 0 t, f u < L

theorem Hit.cap {f : ℝ → ℝ} {L t : ℝ} (h : Hit T f L t) (u : ℝ) (hu : u ∈ Icc 0 t) :
    f u ≤ L := by
  rcases hu.2.eq_or_lt with he | hl
  · exact he.symm ▸ h.eqn.le
  · exact (h.before u ⟨hu.1,hl⟩).le

theorem Hit.predecessor {k : ℕ} {L t : ℝ}
    (h : Hit T (X Z (k+1)) L t) (hμ : 0 < μ) (hZ : IsPreterminalSolution μ T Z)
    (hL : 0 < L) (hn : 0 < X Z (k+2) t) : 0 < X Z k t := by
  have dh := left_slope h.time.1 (X_der hZ h.time k)
    (show IsMaxOn (X Z (k+1)) (Icc 0 t) t from fun u hu => (h.cap u hu).trans_eq h.eqn.symm)
  rw [h.eqn] at dh
  exact pos_of_mul_pos_left ((mul_pos hμ (sq_pos_of_pos hn)).trans_le (sub_nonneg.mp dh)) hL.le

theorem integral_upper {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hb : ∀ u ∈ Icc a b, f u ≤ L) : (∫ t in a..b, f t) ≤ (b-a)*L := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hab (hc.intervalIntegrable_of_Icc hab)
    intervalIntegrable_const hb
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

theorem ordered {k : ℕ} {a b : ℝ} (hμ : 0 ≤ μ) (hZ : IsPreterminalSolution μ T Z)
    (ha : Hit T (X Z k) 1 a) (hb : Hit T (X Z (k+1)) 1 b)
    (h0 : 0 < X Z (k+1) 0) (hsmall : X Z (k+1) 0 * Real.exp T < 1) :
    a < b := by
  by_contra! hba
  have hh := integral_upper hb.time.1.le (X_cont hZ le_rfl hb.time.2 k)
    (fun t ht => ha.cap t ⟨ht.1,ht.2.trans hba⟩)
  have hi : (∫ t in (0:ℝ)..b, X Z k t) ≤ T := by linarith only [hh,hb.time.2]
  have h := X_amp hμ hZ le_rfl hb.time.1.le hb.time.2 k
  rw [hb.eqn] at h
  exact (not_le_of_gt hsmall) (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) h0.le))

theorem long_dose {k : ℕ} {a b K : ℝ} (hμ : 0 ≤ μ) (hZ : IsPreterminalSolution μ T Z)
    (ha : Hit T (X Z k) 1 a) (hb : Hit T (X Z (k+1)) 1 b) (hab : a < b)
    (h0 : 0 < X Z (k+1) 0) (hsmall : X Z (k+1) 0 * Real.exp (T+K) < 1) :
    K < ∫ t in a..b, X Z k t := by
  have hc := X_cont hZ le_rfl ha.time.2 k
  have hh := integral_upper ha.time.1.le hc ha.cap
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable_of_Icc (μ := volume) ha.time.1.le)
    ((X_cont hZ ha.time.1.le hb.time.2 k).intervalIntegrable_of_Icc hab.le)
  by_contra! hlow
  have hi : (∫ t in (0:ℝ)..b, X Z k t) ≤ T+K := by linarith only [hh,hlow,hadd,ha.time.2]
  have h := X_amp hμ hZ le_rfl hb.time.1.le hb.time.2 k
  rw [hb.eqn] at h
  exact (not_le_of_gt hsmall) (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) h0.le))

theorem high_hit {k : ℕ} {a b B : ℝ} (hZ : IsPreterminalSolution μ T Z)
    (ha : Hit T (X Z k) 1 a) (hb : Hit T (X Z (k+1)) 1 b) (hab : a < b)
    (hB : 1 < B) (hd : T*B < ∫ t in a..b, X Z k t) :
    ∃ r, Hit T (X Z k) B r ∧ a < r ∧ r < b := by
  have hc := X_cont hZ ha.time.1.le hb.time.2 k
  have hbig : ∃ u ∈ Icc a b, B < X Z k u := by
    by_contra! h
    have hh := integral_upper hab.le hc h
    exact (not_le_of_gt hd) (hh.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hb.time.2,ha.time.1]) (zero_le_one.trans hB.le)))
  obtain ⟨u,hu,hbu⟩ := hbig
  obtain ⟨r,hr,he,hpr⟩ := first hu.1 (hc.mono (Icc_subset_Icc_right hu.2))
    (ha.eqn.trans_lt hB) hbu
  have hrb := hr.2.trans_le hu.2
  refine ⟨r,⟨⟨ha.time.1.trans hr.1,hrb.trans hb.time.2⟩,he,fun v hv => ?_⟩,hr.1,hrb⟩
  rcases le_total v a with h | h
  · exact (ha.cap v ⟨hv.1,h⟩).trans_lt hB
  · exact hpr v ⟨h,hv.2⟩

end Obukhov.Astra
