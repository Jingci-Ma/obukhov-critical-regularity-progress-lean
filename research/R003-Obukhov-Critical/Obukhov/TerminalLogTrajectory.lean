import Obukhov.TerminalLogClock

/-! First-hit trajectories have a physical lower bound on the remaining time. -/

open Filter Set
open scoped Topology BigOperators

noncomputable section

namespace Obukhov

private lemma clock_seed_eventually_lt (z : L2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, negPart z k < ε := by
  have hh := (summable_sq z).tendsto_atTop_zero
  have h' : ∀ᶠ k : ℕ in atTop, z k ^ 2 < ε ^ 2 :=
    hh.eventually (eventually_lt_nhds (show 0 < ε ^ 2 by positivity))
  filter_upwards [h'] with k hk
  unfold negPart
  exact max_lt (by nlinarith) hε

/-- The negative seed squares in any shell suffix are summable. -/
theorem summable_negPart_sq_seed (z : L2) (N : ℕ) :
    Summable (fun j : ℕ => (negPart z (N+j+1))^2) := by
  have hs : Summable (fun j : ℕ => (z (j+(N+1)))^2) :=
    (summable_nat_add_iff (f := fun j : ℕ => (z j)^2) (N+1)).2 (summable_sq z)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hs
  have hj : j+(N+1)=N+j+1 := by omega
  rw [hj]
  have hn : negPart z (N+j+1) ≤ |z (N+j+1)| :=
    max_le (neg_le_abs _) (abs_nonneg _)
  have h0 : 0 ≤ negPart z (N+j+1) := le_max_right _ _
  exact (pow_le_pow_left₀ h0 hn 2).trans_eq (sq_abs _)

/-- A tail of first hits comes with a geometric lower bound on each remaining
time. The constant E is allowed to depend on the initial datum and shift. -/
theorem exists_terminal_log_clock_data {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hT : 0 < T)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hunbd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖Z t‖ ≤ M) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (E : ℝ), 0 < E ∧ StrictMono τ ∧
      (∀ n, FirstExposureHit Z T (N+n) (τ n)) ∧
      (∀ n, 0 < negPart (Z 0) (N+n+1)) ∧
      (∀ n, T * negPart (Z 0) (N+n+1) * Real.exp 1 ≤ 1/2) ∧
      ∀ n, (Real.sqrt μ)^n ≤ E * (T-τ n) := by
  obtain ⟨N,τ,hτ⟩ := firstExposureHits_of_unbounded hμ hμ1.le hT hZ hunbd
  obtain ⟨E,hE0,hE⟩ := preterminal_negPart_physical hμ hμ1.le hZ
  let Q := Real.sqrt μ
  have hQ : 0 < Q := Real.sqrt_pos.mpr hμ
  let D := Real.log 2 + 2
  let P := T * Real.exp D
  have hP : 0 < P := mul_pos hT (Real.exp_pos _)
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (clock_seed_eventually_lt (Z 0) (show 0 < 1/P by positivity))
  let R := fun n : ℕ => T-τ (K+n)
  have hlarge (n : ℕ) :
      1 ≤ Real.log (1/(T*negPart (Z 0) (N+(K+n)+1))) - (Real.log 2+1) := by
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
    change 1 ≤ Real.log (1/(T*a)) - (Real.log 2+1)
    dsimp [D] at hlt
    linarith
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
    have hh := mul_le_mul_of_nonneg_left (hlarge n) (pow_nonneg hQ.le (N+m))
    change Q^(N+m) * _ ≤ _ at hh
    rw [mul_one] at hh
    rw [show N+K+n = N+m by simp [m,Nat.add_assoc]]
    exact hh.trans (hcharge.trans (mul_le_mul_of_nonneg_left hdelta hE0))
  have hEp : 0 < E := by
    have hR0 : 0 < R 0 := sub_pos.mpr (hτ (K+0)).2.2.1.1.2
    exact pos_of_mul_pos_left ((pow_pos hQ _).trans_le (hlow 0)) hR0.le
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun n => (hτ n).2.2.2
  refine ⟨N+K, fun n => τ (K+n), E/Q^(N+K), div_pos hEp (pow_pos hQ _),
    fun i j hij => hmono (Nat.add_lt_add_left hij K), ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [Nat.add_assoc] using (hτ (K+n)).2.2.1
  · intro n
    simpa only [Nat.add_assoc] using (hτ (K+n)).1
  · intro n
    simpa only [Nat.add_assoc] using (hτ (K+n)).2.1
  · intro n
    have h := hlow n
    rw [pow_add] at h
    have hp : 0 < Q^(N+K) := pow_pos hQ _
    change Q^n ≤ (E/Q^(N+K))*R n
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hp).mpr (by rwa [mul_comm (Q^n)])

/-- A geometric lower clock bound turns into an affine bound on negative log time. -/
theorem remaining_log_le_of_geometric {q E R : ℝ} (hq : 0 < q) (hE : 0 < E)
    {n : ℕ} (hR : 0 < R) (h : q^n ≤ E*R) :
    -Real.log R ≤ (-Real.log q)*(n:ℝ)+Real.log E := by
  have hl := Real.log_le_log (pow_pos hq _) h
  rw [Real.log_pow, Real.log_mul hE.ne' hR.ne'] at hl
  linarith

end Obukhov
