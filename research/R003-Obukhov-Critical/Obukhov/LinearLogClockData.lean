import Obukhov.TerminalLogTrajectory

/-! The full window-length charge controls even logarithmically inflated
inverse-time rates. -/

open Filter Set
open scoped Topology

noncomputable section

namespace Obukhov

/-- Keeping the window-duration factor in the exposure charge gives a
lower bound in terms of the logarithm of the time remaining at its start. -/
theorem firstHit_remaining_log_cost {μ T a b : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < T) (k : ℕ)
    (hcur : negExposure Z k a = 1) (hnext : negExposure Z (k+1) b = 1)
    (hpos : 0 < negPart (Z 0) (k+1))
    (hsmall : T * negPart (Z 0) (k+1) * Real.exp 1 ≤ 1/2) :
    -Real.log (T-a) - (Real.log 2+1-Real.log T) ≤
      negExposure Z k b-negExposure Z k a := by
  let A := negPart (Z 0) (k+1)
  have hTa : 0 < T*A := mul_pos hT hpos
  have hD : 0 < (b-a)*A := mul_pos (sub_pos.mpr hab) hpos
  have hR : 0 < T-a := sub_pos.mpr (hab.trans hb)
  have hcharge := negExposure_log_window_charge hμ.le hZ ha hab hb k hcur hnext
    (hsmall.trans_lt (by norm_num))
  change Real.log ((1-T*A*Real.exp 1)/((b-a)*A))-1 ≤ _ at hcharge
  have he : (1:ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hsmall' : T*A*Real.exp 1 ≤ 1/2 := hsmall
  have hTa1 : T*A ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left he hTa.le
    nlinarith only [hh,hsmall']
  have hratio : T/(2*(T-a)) ≤ (1-T*A*Real.exp 1)/((b-a)*A) := by
    apply (div_le_div_iff₀ (by positivity) hD).mpr
    have h1 := mul_le_mul_of_nonneg_left hTa1 (sub_nonneg.mpr hab.le)
    have h2 := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-T*A*Real.exp 1 by linarith only [hsmall'])
      (show 0 ≤ 2*(T-a) by positivity)
    nlinarith only [h1,h2,hb]
  have hL := Real.log_le_log (show 0 < T/(2*(T-a)) by positivity) hratio
  rw [Real.log_div hT.ne' (by positivity : 2*(T-a) ≠ 0),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hR.ne'] at hL
  linarith only [hL,hcharge]

/-- Any logarithmic upper envelope on normalized negative amplitude imposes
an eventually impossible scalar inequality when its coefficient is below
the physical slope threshold. This theorem supplies the exact scalar data. -/
theorem linearLog_clock_data_of_unbounded {μ T c B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hc : 0 ≤ c)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k : ℕ, (T-t)*negPart (Z t) k ≤
      c*(-Real.log (T-t))+B) :
    ∃ L : ℕ → ℝ, Tendsto L atTop atTop ∧ Monotone L ∧
      ∃ D : ℝ, (∀ n, L n ≤ (-Real.log (Real.sqrt μ))*(n:ℝ)+D) ∧
      (∀ n, 0 ≤ c*L (n+1)+B) ∧
      ∀ n, L n-(Real.log 2+1-Real.log T) ≤ (c*L (n+1)+B)*(L (n+1)-L n) := by
  obtain ⟨N,τ,E,hE,hmono,hfirst,hpos,hsmall,hphys⟩ :=
    exists_terminal_log_clock_data hμ hμ1 hT hZ hunbd
  let L := fun n : ℕ => -Real.log (T-τ n)
  have ht (n : ℕ) := (hfirst n).1
  have hR (n : ℕ) : 0 < T-τ n := sub_pos.mpr (ht n).2
  have hτ := firstExposureHits_tendsto hμ.le hT hZ hfirst
  have hr0 : Tendsto (fun n => T-τ n) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_const_nhds (x := T)).sub hτ
  have hr : Tendsto (fun n => T-τ n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr0,Eventually.of_forall fun n => hR n⟩
  have hl : Tendsto L atTop atTop := by
    have he := Real.tendsto_log_nhdsGT_zero.comp hr
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atBot.1 he (-b)] with n hn
    exact (by simpa [L, Function.comp_def] using neg_le_neg hn)
  have hm : Monotone L := by
    intro i j hij
    exact neg_le_neg (Real.log_le_log (hR j) (sub_le_sub_left (hmono.monotone hij) T))
  have hupper (n : ℕ) := remaining_log_le_of_geometric (Real.sqrt_pos.mpr hμ) hE (hR n) (hphys n)
  refine ⟨L,hl,hm,Real.log E,hupper,?_,?_⟩
  · intro n
    exact (mul_nonneg (hR (n+1)).le (le_max_right _ _)).trans (hbound _ (ht (n+1)) 0)
  intro n
  have hs := hmono (Nat.lt_succ_self n)
  have hnext : negExposure Z (N+n+1) (τ (n+1)) = 1 :=
    by simpa [Nat.add_assoc] using (hfirst (n+1)).2.1
  have hlow := firstHit_remaining_log_cost hμ hT hZ (ht n).1 hs (ht (n+1)).2
    (N+n) (hfirst n).2.1 hnext (hpos n) (hsmall n)
  have hhi := negExposure_window_le_log_clock hZ (ht n).1 hs.le (ht (n+1)).2 (N+n)
    (C := c*L (n+1)+B)
    (fun t ht' => by
      have hstep := Real.log_le_log (hR (n+1)) (sub_le_sub_left ht'.2 T)
      have hα : -Real.log (T-t) ≤ L (n+1) := neg_le_neg hstep
      exact (hbound t ⟨(ht n).1.trans ht'.1,ht'.2.trans_lt (ht (n+1)).2⟩ _).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hα hc) B))
  have heq : Real.log (T-τ n) - Real.log (T-τ (n+1)) = L (n+1)-L n := by
    dsimp [L]
    ring
  rw [heq] at hhi
  exact hlow.trans hhi

end Obukhov
