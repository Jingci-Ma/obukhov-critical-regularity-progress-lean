import Obukhov.FrozenAheadTail

/-! Nonuniform predecessor caps for the moving frozen tail. -/

open Set
noncomputable section
namespace Obukhov

private lemma frozenTailTerms_summable {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : Summable fun n : ℕ => μ^n*(z (j+n))^2 := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ0 hμ1) (sq_nonneg _)).trans_eq (one_mul _)

private lemma frozenTailEnergy_coord_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : (z j)^2 ≤ frozenTailEnergy μ j z := by
  simpa using (frozenTailTerms_summable hμ0 hμ1 j z).le_tsum 0 (fun _ _ => by positivity)

theorem variableCap_frozen_tail {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (H : ℕ → ℝ) (hmono : Monotone H)
    (hw : Summable (fun i : ℕ => (Real.exp (H (i-1))*Z 0 i)^2))
    {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Ico 0 T)
    (hcap : ∀ k ≥ j-1, negExposure Z k t ≤ H k) :
    (∑' i : ℕ, (Z t (j+i))^2) ≤
      (1-μ)⁻¹ * ∑' i : ℕ, (Real.exp (H (j+i-1))*Z 0 (j+i))^2 := by
  let W : L2 := ⟨fun i => Real.exp (H (i-1))*Z 0 i, (memℓp_two_iff _).mpr hw⟩
  have hPow (x a : ℝ) : (Real.exp x*a)^2 = Real.exp (2*x)*a^2 := by
    rw [mul_pow, pow_two (Real.exp x), ← Real.exp_add]
    congr 2
    ring
  have hcomp (i : ℕ) : (Z t (j+i))^2 ≤ frozenTailEnergy μ (j+i) W := by
    let k := j+i-1
    have hk : k+1 = j+i := by dsimp [k]; omega
    have hA := hcap k (by dsimp [k]; omega)
    have hsite := frozenTailEnergy_coord_le hμ0 hμ1.le (k+1) (Z t)
    have htail := frozenTailEnergy_le_exposure hμ0 hμ1.le hZ ht k
    rw [hk] at hsite htail
    have hb : frozenTailEnergy μ (j+i) (Z 0) * Real.exp (2*negExposure Z k t) ≤
        frozenTailEnergy μ (j+i) W := by
      unfold frozenTailEnergy
      rw [← tsum_mul_right]
      have hout : Summable (fun n : ℕ => μ^n * (Z 0 (j+i+n))^2 * Real.exp (2*negExposure Z k t)) :=
        (frozenTailTerms_summable hμ0 hμ1.le (j+i) (Z 0)).mul_right _
      refine hout.tsum_le_tsum (fun n => ?_) (frozenTailTerms_summable hμ0 hμ1.le (j+i) W)
      have hh : negExposure Z k t ≤ H (j+i+n-1) :=
        hA.trans (hmono (by dsimp [k]; omega))
      have hExp := Real.exp_le_exp.mpr (show 2*negExposure Z k t ≤ 2*H (j+i+n-1) by linarith)
      change μ^n * (Z 0 (j+i+n))^2 * Real.exp (2*negExposure Z k t) ≤
        μ^n * (Real.exp (H (j+i+n-1))*Z 0 (j+i+n))^2
      rw [hPow]
      have he := mul_le_mul_of_nonneg_left hExp
        (show 0 ≤ μ^n * (Z 0 (j+i+n))^2 from mul_nonneg (pow_nonneg hμ0 _) (sq_nonneg _))
      simpa [mul_left_comm,mul_comm] using he
    exact hsite.trans (htail.trans hb)
  have hs : Summable (fun i : ℕ => (Z t (j+i))^2) := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq (Z t))
  obtain ⟨htSum, htBound⟩ := frozenTailEnergy_sum_le hμ0 hμ1 j W
  have h := (hs.tsum_le_tsum hcomp htSum).trans htBound
  rw [tsum_geometric_of_lt_one hμ0 hμ1] at h
  exact h

/-- Ordered first hits for variable cumulative-exposure levels. -/
def VariableExposureHit (H : ℕ → ℝ) (Z : ℝ → L2) (T : ℝ) (k : ℕ) (s : ℝ) : Prop :=
  s ∈ Ico 0 T ∧ negExposure Z k s = H k ∧
    ∀ t ∈ Ico 0 s, negExposure Z k t < H k

/-- The variable-level moving window keeps the full critical tail ahead of
its first two shells cold, controlled by a summably weighted initial tail. -/
theorem variableExposureHits_frozen_tail {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (H : ℕ → ℝ) (hmono : Monotone H)
    (hw : Summable (fun i : ℕ => (Real.exp (H (i-1))*Z 0 i)^2))
    {N : ℕ} {τ : ℕ → ℝ}
    (hfirst : ∀ n, VariableExposureHit H Z T (N+n) (τ n)) (hstep : StrictMono τ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (τ n) (τ (n+1))) :
    (∑' i : ℕ, (Z t (N+n+2+i))^2) ≤
      (1-μ)⁻¹ * ∑' i : ℕ, (Real.exp (H (N+n+2+i-1))*Z 0 (N+n+2+i))^2 := by
  have ht0 : 0 ≤ t := (hfirst n).1.1.trans ht.1
  have htT : t < T := ht.2.trans_lt (hfirst (n+1)).1.2
  apply variableCap_frozen_tail hμ0 hμ1 hZ H hmono hw (by omega) ⟨ht0,htT⟩
  intro k hk
  let m := k-N
  have hm : N+m = k := by dsimp [m]; omega
  have hm' : n+1 ≤ m := by dsimp [m]; omega
  have htτ := ht.2.trans (hstep.monotone hm')
  rw [← hm]
  rcases htτ.lt_or_eq with hl | he
  · exact ((hfirst m).2.2 t ⟨ht0,hl⟩).le
  · rw [he, (hfirst m).2.1]

end Obukhov
