import Obukhov.AstraDichotomy

open Filter Set MeasureTheory
open scoped Topology Real Interval
noncomputable section
namespace Obukhov.Astra

variable {μ T B C K : ℝ} {Z : ℝ → L2} {h s : ℕ → ℝ} {N : ℕ} {E : ℕ → ℝ → ℝ}

theorem transfer_step (hμ : 0 < μ) (hZ : IsPreterminalSolution μ T Z)
    (W : Windows T B C K Z h s N) (H : SuffixLaw μ T Z E)
    (hC : 0 < C) (hsmall : μ*(1-μ)⁻¹ ≤ C^2) (hK : π/(2*√μ)+T*C ≤ K)
    (hsign : ∀ i ≥ N, 0 < X Z i (h (i+3))) (j : ℕ) (hj : N ≤ j) :
    E (j+1) (h (j+2)) ≤ μ*E (j+2) (h (j+3)) := by
  let a := h (j+2)
  let b := h (j+3)
  have ha : a ∈ Ioo 0 T := (W.low (j+2) (by omega)).time
  have hb : b ∈ Ioo 0 T := (W.low (j+3) (by omega)).time
  have hab : a < b := W.hstep (j+2) (by omega)
  have hint {t : ℝ} (ht : t ∈ Ioo a b) : t ∈ Ioo 0 T :=
    ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have hp (k : ℕ) (hk : j ≤ k) (t : ℝ) (ht : t ∈ Icc a b) : 0 < X Z k t :=
    backward_pos hμ.le hZ (ha.1.le.trans ht.1)
      (ht.2.trans (W.advance (j := j+3) (k := k+3) (by omega) (by omega)))
      (W.low (k+3) (by omega)).time.2 _ (hsign k (by omega))
  have hm (k : ℕ) (hk : j ≤ k) : MonotoneOn (E (k+1)) (Icc a b) :=
    mono (H.cc ha.1.le hb.2 (k+1)) (fun t ht => H.der k t (hint ht))
      (fun t ht => mul_nonneg (mul_nonneg (by norm_num)
        (hp k hk t (Ioo_subset_Icc_self ht)).le) (sq_nonneg _))
  by_contra! hbad
  let G := fun _ : ℝ => E (j+1) a
  have hq (t : ℝ) (ht : t ∈ Icc a b) : μ*E (j+2) t < G t :=
    (mul_le_mul_of_nonneg_left (hm (j+1) (by omega) ht (right_mem_Icc.mpr hab.le) ht.2)
      hμ.le).trans_lt hbad
  have hs (t : ℝ) (ht : t ∈ Ioo a b) :
      G t ≤ (X Z (j+1) t)^2+μ*E (j+2) t :=
    ((hm j le_rfl) (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht) ht.1.le).trans_eq
      (H.peel (j+1) t)
  have hF (t : ℝ) (ht : t ∈ Ioo a b) : E (j+2) t ≤ (X Z (j+2) t)^2+C^2 := by
    have hco := H.cold (j+3) t fun k hk =>
      W.cold hμ.le hZ (show N ≤ j+3 by omega) hk ⟨(hint ht).1.le,ht.2.le⟩
    rw [H.peel (j+2)]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left hco hμ.le).trans hsmall) _
  have hang := phase_exposure (G := G) (g := fun _ => 0) (y := X Z (j+1))
    hμ hab.le hC.le (H.cc ha.1.le hb.2 (j+2)) continuousOn_const
    (X_cont hZ ha.1.le hb.2 (j+2))
    (fun t ht => H.pos hμ.le _ _ (hp _ (by omega) t ht)) hq
    (fun t ht => H.der (j+1) _ (hint ht)) (fun t _ => hasDerivAt_const t _)
    (fun _ _ => le_rfl)
    (fun t ht => (hp _ (by omega) t (Ioo_subset_Icc_self ht)).le)
    (fun t ht => (hp _ (by omega) t (Ioo_subset_Icc_self ht)).le) hs hF
  have hd : K < ∫ t in a..b, X Z (j+2) t := W.dose _ (by omega)
  have hd' : (b-a)*C ≤ T*C := mul_le_mul_of_nonneg_right
    (by linarith only [ha.1,hb.2]) hC.le
  linarith only [hK,hang,hd,hd']

theorem no_cascade (hμ : 0 < μ) (hm : μ < 1) (hT : 0 < T)
    (hZ : IsPreterminalSolution μ T Z) (H : SuffixLaw μ T Z E)
    (hcompact : CompactTail T Z) (R : Records T Z)
    (hco : ∀ᶠ j : ℕ in atTop, ∃ t ∈ Ico 0 T, 1 < X Z j t) : False := by
  let B := Real.exp (π/(2*√μ)+1)
  have hB : 1 < B := Real.one_lt_exp_iff.mpr (by positivity)
  let C := √(μ*(B^2+μ*(1-μ)⁻¹)+μ*(1-μ)⁻¹)
  have h0 := sub_pos.mpr hm
  have hC : 0 < C := by dsimp [C]; positivity
  have hC2 : C^2 = μ*(B^2+μ*(1-μ)⁻¹)+μ*(1-μ)⁻¹ := Real.sq_sqrt (by positivity)
  have hBC : μ*(B^2+μ*(1-μ)⁻¹) ≤ C^2 := by rw [hC2]; exact le_add_of_nonneg_right (by positivity)
  have hsmall : μ*(1-μ)⁻¹ ≤ C^2 := by rw [hC2]; exact le_add_of_nonneg_left (by positivity)
  let K := max (T*B) (π/(2*√μ)+T*C)
  have hK : 0 ≤ K := (mul_pos hT (zero_lt_one.trans hB)).le.trans (le_max_left _ _)
  obtain ⟨N,h,s,W⟩ := make_windows hμ.le hT hZ hB hC hK
    (show T*B ≤ K from le_max_left _ _) hco hcompact
  have hsign := propagate hμ hm.le hZ W H R rfl hC hBC
  have hstep := transfer_step hμ hZ W H hC hsmall (le_max_right _ _) hsign
  let P := fun j => μ^(j+3)*E (j+1) (h (j+2))
  have hP (j : ℕ) (hj : N ≤ j) : P j ≤ P (j+1) := by
    have hh := mul_le_mul_of_nonneg_left (hstep j hj) (pow_nonneg hμ.le (j+3))
    unfold P
    rw [← mul_assoc,← pow_succ] at hh
    exact hh
  have hbase : 0 < P N := by
    have hp := backward_pos hμ.le hZ (W.low (N+2) (by omega)).time.1.le
      (W.advance (j := N+2) (k := N+4) (by omega) (by omega))
      (W.low (N+4) (by omega)).time.2 _ (hsign (N+1) (by omega))
    exact mul_pos (pow_pos hμ _) (H.pos hμ.le _ _ hp)
  have hlo (j : ℕ) (hj : N ≤ j) : P N ≤ P j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hP j hj)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (H.vanish (P N) hbase)
  let j := max N J
  have ht := (W.low (j+2) (by dsimp [j]; omega)).time
  exact (hlo j (le_max_left _ _)).not_gt
    (hJ (j+1) (by dsimp [j]; omega) _ ⟨ht.1.le,ht.2⟩)

end Obukhov.Astra
