import Obukhov.FrozenAhead

/-! Summed unweighted critical-tail bound ahead of first exposure hits. -/

open Set

noncomputable section
namespace Obukhov

/-- Sum normalized tails by Tonelli. This turns the local geometric bound into
a bound on the full unweighted critical tail. -/
theorem frozenTailEnergy_sum_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (j : ℕ) (z : L2) :
    Summable (fun i : ℕ => frozenTailEnergy μ (j+i) z) ∧
      (∑' i : ℕ, frozenTailEnergy μ (j+i) z) ≤
        (∑' n : ℕ, μ^n) * ∑' i : ℕ, (z (j+i))^2 := by
  let f (p : ℕ × ℕ) := μ^p.1 * (z (j+p.2+p.1))^2
  have hf0 : 0 ≤ f := fun _ => by dsimp [f]; positivity
  have hSq : Summable fun i : ℕ => (z (j+i))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  let E := ∑' i : ℕ, (z (j+i))^2
  have hsum (n : ℕ) : Summable fun i : ℕ => f (n,i) := by
    simpa [f, Nat.add_assoc, Nat.add_comm _ n] using
      ((summable_nat_add_iff n).2 hSq).mul_left (μ^n)
  have hcap (n : ℕ) : (∑' i : ℕ, f (n,i)) ≤ μ^n * E := by
    have h := hSq.sum_add_tsum_nat_add n
    have hsub : (∑' i : ℕ, (z (j+(i+n)))^2) ≤ E := by
      have h0 : 0 ≤ ∑ i ∈ Finset.range n, (z (j+i))^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp [E]
      linarith only [h,h0]
    have h' := mul_le_mul_of_nonneg_left hsub (pow_nonneg hμ0 n)
    simpa [f, tsum_mul_left, Nat.add_assoc] using h'
  have hGeo := (summable_geometric_of_lt_one hμ0 hμ1).mul_right E
  have hProd : Summable f := (summable_prod_of_nonneg hf0).2
    ⟨hsum, Summable.of_nonneg_of_le (fun n => tsum_nonneg fun i => hf0 (n,i)) hcap hGeo⟩
  have hOuter := (summable_prod_of_nonneg hf0).1 hProd |>.2
  have hh := hOuter.tsum_le_tsum hcap hGeo
  have hProd' : Summable (Function.uncurry (fun (n i : ℕ) => f (n,i))) := hProd
  have hComm : (∑' i : ℕ, ∑' n : ℕ, f (n,i)) = (∑' n : ℕ, ∑' i : ℕ, f (n,i)) :=
    Summable.tsum_comm hProd'
  have hf0' : 0 ≤ (fun p : ℕ × ℕ => f p.swap) := fun p => hf0 p.swap
  refine ⟨?_,?_⟩
  · exact (summable_prod_of_nonneg hf0').1 hProd.prod_symm |>.2
  change (∑' i : ℕ, ∑' n : ℕ, f (n,i)) ≤ _
  rw [hComm, ← tsum_mul_right]
  exact hh

/-- Uniformly small full critical tail ahead of a preterminal first-hit window. -/
theorem firstExposureHits_frozen_tail {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {N : ℕ} {τ : ℕ → ℝ}
    (hfirst : ∀ n, FirstExposureHit Z T (N+n) (τ n)) (hstep : StrictMono τ)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (τ n) (τ (n+1))) :
    (∑' i : ℕ, (Z t (N+n+2+i))^2) ≤
      (Real.exp 2 / (1-μ)) * (∑' i : ℕ, (Z 0 (N+n+2+i))^2) := by
  let j := N+n+2
  have hs : Summable fun i : ℕ => (Z t (j+i))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq (Z t))
  obtain ⟨hTailSum,hTail⟩ := frozenTailEnergy_sum_le hμ0 hμ1 j (Z 0)
  have hb := hs.tsum_le_tsum (fun i => firstExposureHits_frozen_coord hμ0 hμ1.le
    hZ hfirst hstep n ht (j+i) (by dsimp [j]; omega)) (hTailSum.mul_left (Real.exp 2))
  rw [tsum_mul_left] at hb
  have hh := mul_le_mul_of_nonneg_left hTail (Real.exp_nonneg 2)
  rw [tsum_geometric_of_lt_one hμ0 hμ1] at hh
  calc
    _ ≤ Real.exp 2 * ∑' i : ℕ, frozenTailEnergy μ (j+i) (Z 0) := hb
    _ ≤ _ := by simpa [j, mul_assoc, div_eq_mul_inv] using hh

end Obukhov
