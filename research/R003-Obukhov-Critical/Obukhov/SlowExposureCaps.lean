import Obukhov.FrozenAheadTail

/-! Explicit slowly diverging thresholds from the mass of the initial tail. -/

open Filter Set
open scoped Topology BigOperators
noncomputable section
namespace Obukhov

private def slowCapMass (z : L2) (k : ℕ) : ℝ :=
  ∑' n : ℕ, ((z (n+(k+1)))^2 + (1/2 : ℝ)^(n+(k+1)))

/-- Every critical datum admits monotone diverging caps whose exponential weights
still preserve square summability and leave neighbouring initial magnitudes small. -/
theorem exists_slow_exposure_caps (z : L2) :
    ∃ H : ℕ → ℝ, Monotone H ∧ Tendsto H atTop atTop ∧
      Summable (fun i : ℕ => (Real.exp (H (i-1))*z i)^2) ∧
      Tendsto (fun k : ℕ => Real.exp (H k) * |z (k+1)|) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun i => (z i)^2 + (1/2 : ℝ)^i
  have hf (i : ℕ) : 0 < f i := by dsimp [f]; positivity
  have hs : Summable f := (summable_sq z).add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let F := slowCapMass z
  have hF_rec (k : ℕ) : F k = f (k+1)+F (k+1) := by
    simpa [F, slowCapMass, f, Nat.add_assoc, show 1+(k+1)=k+2 by omega] using ((summable_nat_add_iff (k+1)).2 hs).tsum_eq_zero_add
  have hF_pos (k : ℕ) : 0 < F k := by
    change 0 < ∑' n : ℕ, f (n+(k+1))
    refine (hf (k+1)).trans_le ?_
    simpa using ((summable_nat_add_iff (k+1)).2 hs).le_tsum 0 (fun _ _ => (hf _).le)
  have hF_mono : Antitone F := antitone_nat_of_succ_le (fun k => by
    rw [hF_rec k]
    linarith only [(hf (k+1)).le])
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hTs : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (k+1), f i) atTop (𝓝 (∑' i, f i)) :=
      hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    convert (tendsto_const_nhds.sub hTs :
      Tendsto (fun k : ℕ => (∑' i, f i) - ∑ i ∈ Finset.range (k+1), f i) atTop
        (𝓝 ((∑' i, f i) - ∑' i, f i))) using 1
    · funext k
      change (∑' n : ℕ, f (n+(k+1))) = _
      linarith only [hs.sum_add_tsum_nat_add (k+1)]
    · simp
  let H := fun k => -Real.log (F k)/4
  have hHmono : Monotone H := by
    intro j k hj
    have hh := Real.log_le_log (hF_pos k) (hF_mono hj)
    dsimp [H]
    linarith only [hh]
  have hHlim : Tendsto H atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [hF_lim.eventually (eventually_lt_nhds (Real.exp_pos (-4*a)))] with k hk
    have hh := Real.log_lt_log (hF_pos k) hk
    rw [Real.log_exp] at hh
    dsimp [H]
    linarith only [hh]
  have hexp (k : ℕ) : (Real.exp (H k))^2 = (Real.sqrt (F k))⁻¹ := by
    rw [pow_two, ← Real.exp_add, show H k + H k = -Real.log (Real.sqrt (F k)) by
      rw [Real.log_sqrt (hF_pos k).le]
      dsimp [H]
      ring, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (hF_pos k))]
  have hfterm (k : ℕ) : (z (k+1))^2 ≤ F k-F (k+1) := by
    rw [hF_rec k]
    dsimp [f]
    nlinarith only [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (k+1)]
  have hsq (k : ℕ) : (Real.exp (H k)*z (k+1))^2 ≤
      2*(Real.sqrt (F k)-Real.sqrt (F (k+1))) := by
    have hk : 0 < Real.sqrt (F k) := Real.sqrt_pos.mpr (hF_pos k)
    rw [mul_pow, hexp, mul_comm _ ((z (k+1))^2), ← div_eq_mul_inv]
    apply (div_le_iff₀ hk).mpr
    nlinarith only [hfterm k, Real.sq_sqrt (hF_pos k).le,
      Real.sq_sqrt (hF_pos (k+1)).le, sq_nonneg (Real.sqrt (F k)-Real.sqrt (F (k+1)))]
  have hw1 : Summable (fun k : ℕ => (Real.exp (H k)*z (k+1))^2) := by
    refine summable_of_sum_range_le (c := 2*Real.sqrt (F 0)) (fun _ => sq_nonneg _) (fun n => ?_)
    have htel : ∑ k ∈ Finset.range n, 2*(Real.sqrt (F k)-Real.sqrt (F (k+1))) =
        2*(Real.sqrt (F 0)-Real.sqrt (F n)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc
      _ ≤ ∑ k ∈ Finset.range n, 2*(Real.sqrt (F k)-Real.sqrt (F (k+1))) :=
        Finset.sum_le_sum (fun k _ => hsq k)
      _ ≤ _ := by rw [htel]; nlinarith only [Real.sqrt_nonneg (F n)]
  have hw : Summable (fun i : ℕ => (Real.exp (H (i-1))*z i)^2) := by
    apply (summable_nat_add_iff 1).1
    simpa using hw1
  have hlim2 : Tendsto (fun k => 2*(Real.sqrt (F k)-Real.sqrt (F (k+1)))) atTop (𝓝 0) := by
    have hR : Tendsto (fun k => Real.sqrt (F k)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hF_lim
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds.mul (hR.sub (hR.comp (tendsto_add_atTop_nat 1))) :
      Tendsto (fun k => 2*(Real.sqrt (F k)-Real.sqrt (F (k+1)))) atTop (𝓝 (2*((0:ℝ)-0))))
  have hL : Tendsto (fun k => (Real.exp (H k)*z (k+1))^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hsq hlim2
  have hR : Tendsto (fun k => Real.sqrt ((Real.exp (H k)*z (k+1))^2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hL
  refine ⟨H,hHmono,hHlim,hw,?_⟩
  simpa only [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le] using hR

end Obukhov
