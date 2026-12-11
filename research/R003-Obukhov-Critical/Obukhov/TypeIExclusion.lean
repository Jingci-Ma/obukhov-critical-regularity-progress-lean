import Obukhov.ExposureSummability
import Obukhov.TypeIWindow

/-! Finite-time unboundedness cannot have Type-I growth of the negative shell sup. -/

open Filter Set
open scoped Topology

noncomputable section

namespace Obukhov

private theorem typeI_horizon_cost {μ T τ σ : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hτ : 0 ≤ τ) (hτσ : τ < σ) (hσ : σ < T) (k : ℕ)
    (hfirst : negExposure Z k τ = 1) (hnext : negExposure Z (k+1) σ = 1)
    (hpos : 0 < negPart (Z 0) (k+1))
    (hsmall : T * negPart (Z 0) (k+1) * Real.exp 1 ≤ 1/2) :
    Real.log (1/(T*negPart (Z 0) (k+1))) - (Real.log 2+1) ≤
      negExposure Z k σ-negExposure Z k τ := by
  let a := negPart (Z 0) (k+1)
  have ha : 0 < a := hpos
  have hTa := mul_pos hT ha
  have hda : 0 < (σ-τ)*a := mul_pos (sub_pos.mpr hτσ) ha
  have hc := negExposure_log_window_charge hμ.le hZ hτ hτσ hσ k hfirst hnext
    (hsmall.trans_lt (by norm_num))
  change Real.log ((1-T*a*Real.exp 1)/((σ-τ)*a))-1 ≤
    negExposure Z k σ-negExposure Z k τ at hc
  have hdT : σ-τ ≤ T := by linarith
  have hratio : (1/2:ℝ)/(T*a) ≤ (1-T*a*Real.exp 1)/((σ-τ)*a) := by
    apply (div_le_div_iff₀ hTa hda).mpr
    have hh := mul_le_mul_of_nonneg_right hdT ha.le
    have hh' := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-T*a*Real.exp 1 by
      change T*a*Real.exp 1 ≤ 1/2 at hsmall
      linarith) hTa.le
    linarith
  have hlog := Real.log_le_log (show 0 < (1/2:ℝ)/(T*a) by positivity) hratio
  rw [show (1/2:ℝ)/(T*a) = (1/(T*a))/2 by ring,
    Real.log_div (show 1/(T*a) ≠ 0 by positivity) (by norm_num : (2:ℝ) ≠ 0)] at hlog
  have hcost : Real.log (1/(T*a)) - (Real.log 2+1) ≤
      negExposure Z k σ-negExposure Z k τ := by linarith
  exact hcost

private lemma typeI_negPart_eventually_lt (z : L2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, negPart z k < ε := by
  have hh := (summable_sq z).tendsto_atTop_zero
  have h' : ∀ᶠ k : ℕ in atTop, z k ^ 2 < ε ^ 2 :=
    hh.eventually (eventually_lt_nhds (show 0 < ε ^ 2 by positivity))
  filter_upwards [h'] with k hk
  unfold negPart
  exact max_lt (by nlinarith) hε

/-- A Type-I upper bound on the negative shell amplitudes over a finite horizon
precludes unbounded critical norm. -/
theorem norm_bounded_of_typeI_negPart {μ T C : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    (hT : 0 < T) (hC : 0 ≤ C) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k, (T-t)*negPart (Z t) k ≤ C) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ B := by
  by_contra hunbd
  obtain ⟨N,τ,hτ⟩ := firstExposureHits_of_unbounded hμ hμ1.le hT hZ hunbd
  obtain ⟨E,hE0,hE⟩ := preterminal_negPart_physical hμ hμ1.le hZ
  let Q := Real.sqrt μ
  have hQ : 0 < Q := Real.sqrt_pos.mpr hμ
  let L := 2*C/Q+1
  have hL : 1 ≤ L := by dsimp [L]; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) hQ.le]
  let D := L + (Real.log 2+1)
  let P := T * Real.exp D
  have hP : 0 < P := mul_pos hT (Real.exp_pos _)
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (typeI_negPart_eventually_lt (Z 0) (show 0 < 1/P by positivity))
  let R := fun n : ℕ => T-τ (K+n)
  have hR (n : ℕ) : 0 < R n := sub_pos.mpr (hτ (K+n)).2.2.1.1.2
  have hlog (n : ℕ) : L ≤ Real.log (1/(T*negPart (Z 0) (N+(K+n)+1))) - (Real.log 2+1) := by
    let a := negPart (Z 0) (N+(K+n)+1)
    have ha : 0 < a := (hτ (K+n)).1
    have hsmall : a < 1/P := hK _ (by omega)
    have hsmall' := (lt_div_iff₀ hP).1 hsmall
    have hTa := mul_pos hT ha
    have hlt : D < Real.log (1/(T*a)) := by
      apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
      apply (lt_div_iff₀ hTa).mpr
      dsimp [P] at hsmall'
      nlinarith only [hsmall']
    change L ≤ Real.log (1/(T*a)) - (Real.log 2+1)
    dsimp [D] at hlt
    linarith
  have hstep (n : ℕ) : R (n+1) ≤ (Q/2)*R n := by
    let m := K+n
    have hu := (hτ m).2.2.1
    have hv := (hτ (m+1)).2.2.1
    have hnext : negExposure Z (N+m+1) (τ (m+1)) = 1 := by
      simpa only [Nat.add_assoc] using hv.2.1
    have hs := (hτ m).2.2.2
    have hlo := typeI_horizon_cost hμ hT hZ hu.1.1 hs hv.1.2 (N+m)
      hu.2.1 hnext (hτ m).1 (hτ m).2.1
    have hhi := typeI_negExposure_window_le_ratio hZ hu.1.1 hs.le hv.1.2 hbound (N+m)
    have hth := (hlog n).trans (hlo.trans hhi)
    have hpos : 0 < R (n+1) := hR _
    have hdelta : τ (m+1)-τ m ≤ R n := by
      dsimp [R,m] at *
      linarith [hv.1.2]
    have heq : T-τ (m+1) = R (n+1) := by simp [R,m,Nat.add_assoc]
    rw [heq] at hth
    have hcdiv : 0 ≤ C/R (n+1) := div_nonneg hC hpos.le
    have hth' := hth.trans (mul_le_mul_of_nonneg_left hdelta hcdiv)
    by_contra! hbad
    have hcomp : (C/R (n+1))*R n ≤ 2*C/Q := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hpos hQ).mpr
      have hbad' := mul_le_mul_of_nonneg_left hbad.le hC
      nlinarith only [hbad']
    dsimp [L] at hth'
    linarith [hth'.trans hcomp]
  have hlow (n : ℕ) : Q^(N+K+n) ≤ E*R n := by
    let m := K+n
    have hu := (hτ m).2.2.1
    have hv := (hτ (m+1)).2.2.1
    have hnext : negExposure Z (N+m+1) (τ (m+1)) = 1 := by
      simpa only [Nat.add_assoc] using hv.2.1
    have hcharge := firstHit_weighted_charge hμ hT hZ hE hu.1.1 (hτ m).2.2.2 hv.1.2
      (N+m) hu.2.1 hnext (hτ m).1 (hτ m).2.1
    have hdelta : τ (m+1)-τ m ≤ R n := by
      dsimp [R,m] at *
      linarith [hv.1.2]
    have hlog' := hL.trans (hlog n)
    have hh := mul_le_mul_of_nonneg_left hlog' (pow_nonneg hQ.le (N+m))
    change Q^(N+m) * _ ≤ _ at hh
    rw [mul_one] at hh
    rw [show N+K+n = N+m by simp [m,Nat.add_assoc]]
    exact hh.trans (hcharge.trans (mul_le_mul_of_nonneg_left hdelta hE0))
  have hupper (n : ℕ) : R n ≤ (Q/2)^n * R 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact (hstep n).trans
        ((mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ Q/2)).trans_eq
          (by rw [pow_succ']; ring))
  have hratio (n : ℕ) : Q^(N+K) ≤ E * R 0 * (1/2)^n := by
    have hh := (hlow n).trans (mul_le_mul_of_nonneg_left (hupper n) hE0)
    rw [pow_add, show Q/2 = Q*(1/2) by ring, mul_pow] at hh
    apply le_of_mul_le_mul_right _ (pow_pos hQ n)
    nlinarith only [hh]
  let B := E*R 0+1
  have hB : 0 < B := by dsimp [B]; linarith [mul_nonneg hE0 (hR 0).le]
  have ha : 0 < Q^(N+K)/B := div_pos (pow_pos hQ _) hB
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/2:ℝ) < 1)
  have hn' := (lt_div_iff₀ hB).mp hn
  have hp : 0 ≤ (1/2:ℝ)^n := by positivity
  dsimp [B] at hn'
  nlinarith only [hratio n, hn', hp]

/-- Type-I bounded negative amplitudes imply actual continuation past the horizon. -/
theorem extend_of_typeI_negPart {μ T C : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1)
    (hT : 0 < T) (hC : 0 ≤ C) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hbound : ∀ t ∈ Ico 0 T, ∀ k, (T-t)*negPart (Z t) k ≤ C) :
    ∃ S > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 S, HasDerivWithinAt W (F μ (W t)) (Icc 0 S) t := by
  obtain ⟨B,hB⟩ := norm_bounded_of_typeI_negPart hμ hμ1 hT hC hZ hbound
  exact extend_of_preterminal_norm_bound hμ.le hμ1.le hT hZ hB

/-- A Type-I upper bound need hold only near the finite terminal time. -/
theorem norm_bounded_of_typeI_negPart_near_terminal {μ T s C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hbound : ∀ t ∈ Ico s T, ∀ k, (T-t)*negPart (Z t) k ≤ C) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ B := by
  have hT := hs.1.trans_lt hs.2
  have hZc : ContinuousOn Z (Icc 0 s) := by
    intro t ht
    exact ((hZ t ⟨ht.1,ht.2.trans_lt hs.2⟩).mono
      (fun _ hu => ⟨hu.1,hu.2.trans_lt hs.2⟩)).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,hs.1⟩)
  refine norm_bounded_of_typeI_negPart hμ hμ1 hT
    (C := max C (T*B)) ((mul_nonneg hT.le hB0).trans (le_max_right _ _)) hZ ?_
  intro t ht k
  by_cases hts : s ≤ t
  · exact (hbound t ⟨hts,ht.2⟩ k).trans (le_max_left _ _)
  have hs' : t ≤ s := (not_le.mp hts).le
  have hb : negPart (Z t) k ≤ B :=
    (max_le ((neg_le_abs _).trans (abs_apply_le (Z t) k)) (norm_nonneg _)).trans
      (hB t ⟨ht.1,hs'⟩)
  have hprod := mul_le_mul (show T-t ≤ T by linarith [ht.1]) hb
    (show 0 ≤ negPart (Z t) k from le_max_right _ _) hT.le
  exact hprod.trans (le_max_right _ _)

/-- Every putative finite-time singular trajectory has arbitrarily late normalized
negative amplitudes exceeding any proposed Type-I constant. -/
theorem exists_typeI_negPart_violation {μ T s C : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ B) :
    ∃ t ∈ Ico s T, ∃ k : ℕ, C < (T-t)*negPart (Z t) k := by
  by_contra! hbound
  exact hunbd (norm_bounded_of_typeI_negPart_near_terminal hμ hμ1 hs hZ hbound)

end Obukhov
