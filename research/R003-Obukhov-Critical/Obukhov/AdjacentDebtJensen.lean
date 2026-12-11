import Obukhov.PeakSeedDebt
import Obukhov.ExactConeMaxima
import Mathlib.Algebra.BigOperators.Intervals

open Set
open scoped BigOperators
namespace Obukhov

/-- Finite log-Jensen for a positive sequence over a nonempty initial segment. -/
theorem sum_log_le_log_total {d : ℕ} (hd : 0 < d) {f : ℕ → ℝ}
    (hf : ∀ i < d, 0 < f i) :
    (∑ i ∈ Finset.range d, Real.log (f i)) ≤
      (d:ℝ)*(Real.log (∑ i ∈ Finset.range d, f i)-Real.log d) := by
  let F := ∑ i ∈ Finset.range d, f i
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hF : 0 < F := Finset.sum_pos (fun i hi => (hf i (Finset.mem_range.mp hi)))
    ⟨0,Finset.mem_range.mpr hd⟩
  let M := F/d
  have hM : 0 < M := div_pos hF hd'
  have hp (i : ℕ) (hi : i ∈ Finset.range d) : Real.log (f i)-Real.log M ≤ f i/M-1 := by
    have hfi := hf i (Finset.mem_range.mp hi)
    rw [← Real.log_div hfi.ne' hM.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hfi hM)
  have hh := Finset.sum_le_sum hp
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    ←Finset.sum_div] at hh
  have hcalc : (∑ i ∈ Finset.range d, f i)/M = (d:ℝ) := by
    change F/M=_
    dsimp [M]
    field_simp
  rw [hcalc] at hh
  have hlog : Real.log M = Real.log F-Real.log d := Real.log_div hF.ne' hd'.ne'
  rw [hlog] at hh
  linarith only [hh]

/-- Scalar summation of signed adjacent log debts, including the exact
arithmetic-series cost of the geometric suffix comparison. -/
theorem sum_adjacent_log_debt {d : ℕ} {μ C A : ℝ} {p q D : ℕ → ℝ}
    (hd : 0 < d) (hμ : 0 < μ) (hC : 0 < C) (hA : 0 < A)
    (hp : ∀ i < d, 0 < p i)
    (hq : ∀ i < d, μ^i*(C/A^2) ≤ q i)
    (hD : ∀ i < d, 2*D i = Real.log (q i)-Real.log (p i)) :
    (d:ℝ)*(Real.log C/2-Real.log A+(Real.log d-
      Real.log (∑ i ∈ Finset.range d, p i))/2) +
        Real.log μ*(d:ℝ)*((d:ℝ)-1)/4 ≤ ∑ i ∈ Finset.range d, D i := by
  have hj := sum_log_le_log_total hd hp
  have hb : 0 < C/A^2 := div_pos hC (sq_pos_of_pos hA)
  have hl (i : ℕ) (hi : i ∈ Finset.range d) :
      (i:ℝ)*Real.log μ+Real.log C-2*Real.log A-Real.log (p i) ≤ 2*D i := by
    have h := Real.log_le_log (mul_pos (pow_pos hμ _) hb) (hq i (Finset.mem_range.mp hi))
    rw [Real.log_mul (pow_ne_zero i hμ.ne') hb.ne',Real.log_pow,
      Real.log_div hC.ne' (pow_ne_zero _ hA.ne'),Real.log_pow] at h
    rw [hD i (Finset.mem_range.mp hi)]
    push_cast at h
    linarith only [h]
  have hh := Finset.sum_le_sum hl
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,←Finset.sum_mul,←Finset.mul_sum] at hh
  have hi : (∑ i ∈ Finset.range d, (i:ℝ))*2 = (d:ℝ)*((d:ℝ)-1) := by
    have hh' := congrArg (fun n : ℕ => (n:ℝ)) (Finset.sum_range_id_mul_two d)
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd.ne')] at hh'
    exact hh'
  have hmult := congrArg (fun r : ℝ => r*(Real.log μ)) hi
  nlinarith only [hh,hj,hmult]

private theorem earlier_suffix_peel {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (n : ℕ) (z : L2) (i : ℕ) (hi : i ≤ n) :
    μ^i*frozenTailEnergy μ n z ≤ frozenTailEnergy μ (n-i) z := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i ≤ n := by omega
    have he : n-(i+1)+1 = n-i := by omega
    have hh := mul_le_mul_of_nonneg_left (ih hi') hμ
    rw [frozenTailEnergy_peel hμ hμ1 (n-(i+1)) z ,he,pow_succ',mul_assoc]
    exact (by simpa only [mul_assoc] using hh :
      μ*(μ^i*frozenTailEnergy μ n z) ≤ μ*frozenTailEnergy μ (n-i) z).trans
      (le_add_of_nonneg_left (sq_nonneg _))

/-- Any positive normalized suffix peak forces an explicit sum of signed
effective doses across the preceding block of adjacent shell boundaries. -/
theorem adjacent_effective_suffix_debt {μ T S a u : ℝ} {Z : ℝ → L2}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u < T) (huS : u < S)
    (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n)
    (hC : 0 < properConeTail μ S Z u n) :
    let C := properConeTail μ S Z u n
    let F := ∑ i ∈ Finset.range d, frozenTailEnergy μ (n-i) (Z a)
    (d:ℝ)*(Real.log C/2-Real.log (S-u)+(Real.log d-Real.log F)/2) +
      Real.log μ*(d:ℝ)*((d:ℝ)-1)/4 ≤
      ∑ i ∈ Finset.range d, ∫ t in a..u, effectiveSuffixDose μ Z (n-i-1) t := by
  let C := properConeTail μ S Z u n
  let A := S-u
  have hA : 0 < A := sub_pos.mpr huS
  have hE : C/A^2 = frozenTailEnergy μ n (Z u) := by
    dsimp [C,A,properConeTail]
    field_simp [sub_ne_zero.mpr (ne_of_gt huS)]
  have hq (i : ℕ) (hi : i < d) : μ^i*(C/A^2) ≤ frozenTailEnergy μ (n-i) (Z u) := by
    rw [hE]
    exact earlier_suffix_peel hμ.le hμ1 n (Z u) i (by omega)
  have hqpos (i : ℕ) (hi : i < d) : 0 < frozenTailEnergy μ (n-i) (Z u) :=
    (mul_pos (pow_pos hμ _) (div_pos hC (sq_pos_of_pos hA))).trans_le (hq i hi)
  have hpred (i : ℕ) (hi : i < d) : n-i-1+1 = n-i := by omega
  have hp (i : ℕ) (hi : i < d) : 0 < frozenTailEnergy μ (n-i) (Z a) := by
    have hh := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ ha hau hu (n-i-1)
    rw [hpred i hi] at hh
    exact pos_of_mul_pos_left ((hqpos i hi).trans_le hh) (Real.exp_nonneg _)
  apply sum_adjacent_log_debt hd hμ hC hA hp hq
  intro i hi
  have hh := effective_suffix_dose_exact hμ hμ1 hZ ha hau hu (n-i-1)
    (by simpa only [hpred i hi] using hqpos i hi)
  rwa [hpred i hi] at hh

end Obukhov
