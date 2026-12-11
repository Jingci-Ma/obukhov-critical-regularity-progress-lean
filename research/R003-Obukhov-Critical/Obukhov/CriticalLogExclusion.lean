import Obukhov.LinearLogExclusion
import Obukhov.TerminalClockDeficit

/-! At the critical logarithmic coefficient the seed cost and the physical
log-clock deficit give a contradiction even with an additive constant. -/

open Filter Set
open scoped Topology

noncomputable section

namespace Obukhov

/-- The duration and the initial seed both enter the first-hit charge. -/
theorem firstHit_remaining_log_seed_cost {μ T a b : ℝ} (hμ : 0 < μ)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < T) (k : ℕ)
    (hcur : negExposure Z k a = 1) (hnext : negExposure Z (k+1) b = 1)
    (hpos : 0 < negPart (Z 0) (k+1))
    (hsmall : T*negPart (Z 0) (k+1)*Real.exp 1 ≤ 1/2) :
    -Real.log (T-a) + (-Real.log (negPart (Z 0) (k+1))-(Real.log 2+1)) ≤
      negExposure Z k b-negExposure Z k a := by
  let A := negPart (Z 0) (k+1)
  have hA : 0 < A := hpos
  have hR : 0 < T-a := sub_pos.mpr (hab.trans hb)
  have hD : 0 < (b-a)*A := mul_pos (sub_pos.mpr hab) hA
  have hcharge := negExposure_log_window_charge hμ.le hZ ha hab hb k hcur hnext
    (hsmall.trans_lt (by norm_num))
  change Real.log ((1-T*A*Real.exp 1)/((b-a)*A))-1 ≤ _ at hcharge
  have hnum : (1/2:ℝ) ≤ 1-T*A*Real.exp 1 := by change T*A*Real.exp 1 ≤ 1/2 at hsmall; linarith
  have hratio : (1/2:ℝ)/((T-a)*A) ≤ (1-T*A*Real.exp 1)/((b-a)*A) := by
    apply (div_le_div_iff₀ (mul_pos hR hA) hD).mpr
    have hh := mul_le_mul_of_nonneg_right (show b-a ≤ T-a by linarith [hb]) hA.le
    have hh' := mul_le_mul_of_nonneg_right hnum (mul_pos hR hA).le
    linarith only [hh,hh']
  have hl := Real.log_le_log (show 0 < (1/2:ℝ)/((T-a)*A) by positivity) hratio
  rw [Real.log_div (by norm_num : (1/2:ℝ) ≠ 0) (mul_pos hR hA).ne',
    Real.log_mul hR.ne' hA.ne', one_div, Real.log_inv] at hl
  change -Real.log (T-a) + (-Real.log A-(Real.log 2+1)) ≤ _
  linarith only [hl,hcharge]

/-- The exact critical coefficient also fails when accompanied by any
bounded additive correction. -/
theorem one_lt_linearLog_coefficient_of_unbounded {μ T c B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T) (hc : 0 ≤ c)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k : ℕ, (T-t)*negPart (Z t) k ≤
      c*(-Real.log (T-t))+B) :
    1 < c*(-Real.log (Real.sqrt μ)) := by
  have hbase := one_le_linearLog_coefficient_of_unbounded hμ hμ1 hT hc hZ hunbd hbound
  rcases hbase.lt_or_eq with h | hcrit
  · exact h
  exfalso
  obtain ⟨N,τ,E,hE,hmono,hfirst,hpos,hsmall,_⟩ :=
    exists_terminal_log_clock_data hμ hμ1 hT hZ hunbd
  obtain ⟨M,hM0,hM⟩ := preterminal_negPart_physical hμ hμ1.le hZ
  let Q := Real.sqrt μ
  let A := -Real.log Q
  have hQ : 0 < Q := Real.sqrt_pos.mpr hμ
  have hQ1 : Q < 1 := by dsimp [Q]; simpa using Real.sqrt_lt_sqrt hμ.le hμ1
  have hA : 0 < A := neg_pos.mpr (Real.log_neg hQ hQ1)
  let R := fun n : ℕ => T-τ n
  let L := fun n : ℕ => -Real.log (R n)
  let a := fun n : ℕ => negPart (Z 0) (N+n+1)
  let D := fun n : ℕ => -Real.log (a n)-(Real.log 2+1)
  let G := fun n : ℕ => Real.log (L n)
  have ht (n : ℕ) := (hfirst n).1
  have hR (n : ℕ) : 0 < R n := sub_pos.mpr (ht n).2
  have hτ := firstExposureHits_tendsto hμ.le hT hZ hfirst
  have hr0 : Tendsto R atTop (𝓝 (0:ℝ)) := by
    simpa [R] using (tendsto_const_nhds (x := T)).sub hτ
  have hr : Tendsto R atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr0,Eventually.of_forall hR⟩
  have hl : Tendsto L atTop atTop := by
    have he := Real.tendsto_log_nhdsGT_zero.comp hr
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atBot.1 he (-b)] with n hn
    simpa [L, Function.comp_def] using neg_le_neg hn
  have hg : Tendsto G atTop atTop := Real.tendsto_log_atTop.comp hl
  have ha0 : Tendsto a atTop (𝓝 (0:ℝ)) := by
    have h := (summable_negPart_sq_seed (Z 0) N).tendsto_atTop_zero
    have he : (fun n => Real.sqrt ((a n)^2)) = a := by
      funext n
      exact Real.sqrt_sq (le_max_right _ _)
    rw [← he]
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h
  have haar : Tendsto a atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0,Eventually.of_forall hpos⟩
  have hd : Tendsto D atTop atTop := by
    have he := Real.tendsto_log_nhdsGT_zero.comp haar
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atBot.1 he (-(b+(Real.log 2+1)))] with n hn
    change b ≤ -Real.log (a n)-(Real.log 2+1)
    change Real.log (a n) ≤ -(b+(Real.log 2+1)) at hn
    linarith
  have hcharge (n : ℕ) : L n+D n ≤
      negExposure Z (N+n) (τ (n+1))-negExposure Z (N+n) (τ n) := by
    have hnext : negExposure Z (N+n+1) (τ (n+1)) = 1 :=
      by simpa [Nat.add_assoc] using (hfirst (n+1)).2.1
    exact firstHit_remaining_log_seed_cost hμ hZ (ht n).1 (hmono (Nat.lt_succ_self n))
      (ht (n+1)).2 (N+n) (hfirst n).2.1 hnext (hpos n) (hsmall n)
  have hstep : ∀ᶠ n : ℕ in atTop, 0 ≤ c*L (n+1)+B ∧
      L n+D n ≤ (c*L (n+1)+B)*(L (n+1)-L n) := Eventually.of_forall fun n => by
    have hs := hmono (Nat.lt_succ_self n)
    have h0 : 0 ≤ c*L (n+1)+B :=
      (mul_nonneg (hR (n+1)).le (le_max_right _ _)).trans (hbound _ (ht (n+1)) 0)
    refine ⟨h0,(hcharge n).trans ?_⟩
    have hhi := negExposure_window_le_log_clock hZ (ht n).1 hs.le (ht (n+1)).2 (N+n)
      (C := c*L (n+1)+B)
      (fun t ht' => by
        have hα : -Real.log (T-t) ≤ L (n+1) :=
          neg_le_neg (Real.log_le_log (hR (n+1)) (sub_le_sub_left ht'.2 T))
        exact (hbound t ⟨(ht n).1.trans ht'.1,ht'.2.trans_lt (ht (n+1)).2⟩ _).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hα hc) B))
    have heq : Real.log (T-τ n)-Real.log (T-τ (n+1)) = L (n+1)-L n := by
      dsimp [L,R]
      ring
    rw [heq] at hhi
    exact hhi
  have hupper : ∀ᶠ n : ℕ in atTop, L n+G n ≤ A*(n:ℝ)+(Real.log (M+1)+A*(N:ℝ)) := by
    filter_upwards [tendsto_atTop.1 hl 1,tendsto_atTop.1 hd 0] with n hn hdn
    have hLp : 0 < L n := zero_lt_one.trans_le hn
    have hs := hmono (Nat.lt_succ_self n)
    have hphy := hits_physical_window hZ hM (ht n).1 hs.le (ht (n+1)).2 (N+n)
    have hcq := mul_le_mul_of_nonneg_left (hcharge n) (pow_nonneg hQ.le (N+n))
    have hprod : Q^(N+n)*L n ≤ (M+1)*R n := by
      have hlw : Q^(N+n)*L n ≤ Q^(N+n)*(L n+D n) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdn) (pow_nonneg hQ.le _)
      have hcore := hlw.trans (hcq.trans hphy)
      have hδ : τ (n+1)-τ n ≤ R n := by dsimp [R]; linarith [(ht (n+1)).2]
      exact (hcore.trans (mul_le_mul_of_nonneg_left hδ hM0)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (hR n).le)
    have hlog := Real.log_le_log (mul_pos (pow_pos hQ _) hLp) hprod
    rw [Real.log_mul (pow_ne_zero _ hQ.ne') hLp.ne', Real.log_pow,
      Real.log_mul (by positivity : M+1 ≠ 0) (hR n).ne', Nat.cast_add] at hlog
    dsimp [A,G]
    change (L n)+Real.log (L n) ≤ _
    dsimp [L]
    linarith only [hlog]
  exact false_of_eventual_critical_clock_deficit hA hc hcrit.symm hd hg hupper hstep

/-- Even a near-terminal logarithmic bound of coefficient c at or below the
threshold, with arbitrary additive constant, must fail arbitrarily late. -/
theorem exists_criticalLog_negPart_violation {μ T s c B : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    (hc : 0 ≤ c) (hsmall : c*(-Real.log (Real.sqrt μ)) ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ t ∈ Ico s T, ∃ k : ℕ, c*(-Real.log (T-t))+B < (T-t)*negPart (Z t) k := by
  by_contra! hbound
  have hT := hs.1.trans_lt hs.2
  have hZc : ContinuousOn Z (Icc 0 s) := by
    intro t ht
    exact ((hZ t ⟨ht.1,ht.2.trans_lt hs.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hs.2⟩)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  let B' := max B (T*M + c*Real.log T)
  have hglob : ∀ t ∈ Ico 0 T, ∀ k : ℕ,
      (T-t)*negPart (Z t) k ≤ c*(-Real.log (T-t))+B' := by
    intro t ht k
    by_cases ht' : s ≤ t
    · exact (hbound t ⟨ht',ht.2⟩ k).trans (add_le_add_left (le_max_left _ _) _)
    have hs' : t ≤ s := (not_le.mp ht').le
    have hpart : negPart (Z t) k ≤ M :=
      (max_le ((neg_le_abs _).trans (abs_apply_le (Z t) k)) (norm_nonneg _)).trans
        (hM t ⟨ht.1,hs'⟩)
    have hR : T-t ≤ T := by linarith [ht.1]
    have hprod := mul_le_mul hR hpart
      (show 0 ≤ negPart (Z t) k from le_max_right _ _) hT.le
    have hlog := Real.log_le_log (sub_pos.mpr ht.2) hR
    have hh := mul_le_mul_of_nonneg_left hlog hc
    have hB' : T*M+c*Real.log T ≤ B' := le_max_right _ _
    linarith only [hprod,hh,hB']
  exact (not_lt_of_ge hsmall) (one_lt_linearLog_coefficient_of_unbounded
    hμ hμ1 hT hc hZ hunbd hglob)

end Obukhov
