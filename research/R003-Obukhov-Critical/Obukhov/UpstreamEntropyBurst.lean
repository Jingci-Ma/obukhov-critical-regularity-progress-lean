import Obukhov.UpstreamEntropyProper

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Obukhov

/-- A hot successor cannot be hidden in the Young entropy when its
predecessor is still relatively small. -/
theorem entropy_density_ge_of_hot_successor {r w ε : ℝ} (hr : 0 < r) (hw : 0 < w)
    (hε : 0 < ε) (k : ℕ) (U : ℕ → ℝ)
    (hhot : 2*w*(|U (k+1)|+ε) ≤ r*|U (k+2)|) :
    r^2*(U (k+2))^2/(4*w*(|U (k+1)|+ε)) ≤ upstreamEntropyDensity r w ε k U := by
  let A := w*(|U (k+1)|+ε)
  let B := r*|U (k+2)|
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have he : (Real.sqrt A)^2 = A := Real.sq_sqrt hA.le
  have hlin : B/2 ≤ B-A := by dsimp [A,B] at *; linarith only [hhot]
  have hpow := pow_le_pow_left₀ (div_nonneg hB (by norm_num : (0:ℝ) ≤ 2)) hlin 2
  have hratio := div_le_div_of_nonneg_right hpow hA.le
  have heq : (Real.sqrt A - B/Real.sqrt A)^2 = (B-A)^2/A := by
    have he' : Real.sqrt A - B/Real.sqrt A = (A-B)/Real.sqrt A := by
      apply (eq_div_iff hs.ne').2
      rw [sub_mul,div_mul_cancel₀ _ hs.ne',←pow_two,he]
    rw [he',div_pow,he]
    congr 1
    ring
  have hb : (B/2)^2/A = r^2*(U (k+2))^2/(4*w*(|U (k+1)|+ε)) := by
    rw [div_pow,show (2:ℝ)^2=4 by norm_num,div_div]
    dsimp only [A,B]
    rw [mul_pow,sq_abs,mul_assoc]
  rw [←hb]
  refine (hratio.trans_eq heq.symm).trans ?_
  unfold upstreamEntropyDensity
  exact le_add_of_nonneg_right (div_nonneg (upstream_orientation_residual_nonneg _ _ _ hε) hw.le)

/-- A lower bound for the entropy deposited while a hot successor
persists and its predecessor grows at most linearly in time. -/
theorem entropy_burst_of_linear_predecessor {a b r w ε K L Y : ℝ}
    (hab : a ≤ b) (hr : 0 < r) (hw : 0 < w) (hε : 0 < ε)
    (hK : 0 < K) (hL : 0 < L) (hY : 0 ≤ Y) (k : ℕ)
    {U : ℝ → ℕ → ℝ} (hc : ∀ j, ContinuousOn (fun t => U t j) (Icc a b))
    (hYt : ∀ t ∈ Icc a b, Y ≤ |U t (k+2)|)
    (hcap : ∀ t ∈ Icc a b, |U t (k+1)|+ε ≤ K+L*(t-a))
    (hhot : ∀ t ∈ Icc a b, 2*w*(|U t (k+1)|+ε) ≤ r*|U t (k+2)|) :
    r^2*Y^2/(4*w*L)*Real.log (1+L*(b-a)/K) ≤
      ∫ t in a..b, upstreamEntropyDensity r w ε k (U t) := by
  let P := r^2*Y^2/(4*w)
  let Q := fun t => K+L*(t-a)
  have hQ (t : ℝ) (ht : t ∈ Icc a b) : 0 < Q t :=
    add_pos_of_pos_of_nonneg hK (mul_nonneg hL.le (sub_nonneg.mpr ht.1))
  have hcQ : Continuous Q := by unfold Q; fun_prop
  have hcJ : ContinuousOn (fun t => P/Q t) (Icc a b) :=
    continuousOn_const.div hcQ.continuousOn (fun t ht => (hQ t ht).ne')
  have hI : IntervalIntegrable (fun t => P/Q t) volume a b := hcJ.intervalIntegrable_of_Icc hab
  have hEntropy : IntervalIntegrable (fun t => upstreamEntropyDensity r w ε k (U t))
      volume a b := (upstreamEntropyDensity_continuousOn hw hε hc k).intervalIntegrable_of_Icc hab
  have hle := intervalIntegral.integral_mono_on (μ := volume) hab hI hEntropy (fun t ht => by
    have hD : 0 < |U t (k+1)|+ε := by positivity
    have hp : 0 ≤ P := by dsimp [P]; positivity
    have hYsq := pow_le_pow_left₀ hY (hYt t ht) 2
    have hnum : P ≤ r^2*(U t (k+2))^2/(4*w) := by
      rw [sq_abs] at hYsq
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYsq (sq_nonneg _))
        (by positivity)
    calc
      _ ≤ P/(|U t (k+1)|+ε) := div_le_div_of_nonneg_left hp hD (hcap t ht)
      _ ≤ r^2*(U t (k+2))^2/(4*w*(|U t (k+1)|+ε)) := by
        rw [←div_div]
        exact div_le_div_of_nonneg_right hnum hD.le
      _ ≤ _ := entropy_density_ge_of_hot_successor hr hw hε k (U t) (hhot t ht))
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => P/L*Real.log (Q s)) (P/Q t) t := by
    have hD : HasDerivAt Q L t := by
      simpa [Q] using ((((hasDerivAt_id t).sub_const a).const_mul L).const_add K)
    have hh := (hD.log (hQ t (Ioo_subset_Icc_self ht)).ne').const_mul (P/L)
    convert hh using 1
    field_simp [hL.ne']
  have hLcon : ContinuousOn (fun s => P/L*Real.log (Q s)) (Icc a b) :=
    continuousOn_const.mul (hcQ.continuousOn.log (fun t ht => (hQ t ht).ne'))
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hLcon hder hI
  have hAlgebra : P/L*Real.log (Q b) - P/L*Real.log (Q a) =
      r^2*Y^2/(4*w*L)*Real.log (1+L*(b-a)/K) := by
    rw [←mul_sub, show Q a = K by simp [Q], ←Real.log_div (hQ b ⟨hab,le_rfl⟩).ne' hK.ne']
    rw [show Q b/K = 1+L*(b-a)/K by dsimp [Q]; field_simp]
    dsimp [P]
    rw [div_div]
  exact (hval.trans hAlgebra).symm.le.trans hle

end Obukhov
