import Obukhov.AstraOrdered

open Filter Set MeasureTheory
open scoped Topology Real Interval
noncomputable section
namespace Obukhov.Astra

/-- These are properties of the physical suffixes only. -/
structure SuffixLaw (μ T : ℝ) (Z : ℝ → L2) (E : ℕ → ℝ → ℝ) : Prop where
  peel : ∀ k t, E k t = (X Z k t)^2+μ*E (k+1) t
  nn : ∀ k t, 0 ≤ E k t
  cont : ∀ k, ContinuousOn (E k) (Ico 0 T)
  der : ∀ k, ∀ t ∈ Ioo 0 T, HasDerivAt (E (k+1)) (2*X Z k t*(X Z (k+1) t)^2) t
  cold : ∀ k t, (∀ j ≥ k, 0 < X Z j t ∧ X Z j t ≤ 1) → E k t ≤ (1-μ)⁻¹
  vanish : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ t ∈ Ico 0 T, μ^(k+2)*E k t < ε

variable {μ T B C K : ℝ} {Z : ℝ → L2} {h s : ℕ → ℝ} {N : ℕ} {E : ℕ → ℝ → ℝ}

theorem SuffixLaw.pos (H : SuffixLaw μ T Z E) (hμ : 0 ≤ μ)
    (k : ℕ) (t : ℝ) (hp : 0 < X Z k t) : 0 < E k t := by
  rw [H.peel k]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (mul_nonneg hμ (H.nn _ _))

theorem SuffixLaw.cc (H : SuffixLaw μ T Z E) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b < T) (k : ℕ) : ContinuousOn (E k) (Icc a b) :=
  (H.cont k).mono fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩

set_option maxHeartbeats 650000 in
theorem sign_step (hμ : 0 < μ) (hZ : IsPreterminalSolution μ T Z)
    (W : Windows T B C K Z h s N) (H : SuffixLaw μ T Z E)
    (hB : B = Real.exp (π/(2*√μ)+1)) (hC : 0 < C)
    (hBC : μ*(B^2+μ*(1-μ)⁻¹) ≤ C^2) {j : ℕ} (hj : N ≤ j)
    (hflip : X Z j (h (j+3)) ≤ 0) : X Z (j+1) (s (j+3)) ≤ 0 := by
  by_contra! htip
  have hB0 : 0 < B := hB.symm ▸ Real.exp_pos _
  let a := h (j+3)
  let b := s (j+3)
  have hj' : N ≤ j+3 := by omega
  have ha : a ∈ Ioo 0 T := (W.low _ hj').time
  have hb : b ∈ Ioo 0 T := (W.high _ hj').time
  have hab : a < b := W.left _ hj'
  have hint {t : ℝ} (ht : t ∈ Ioo a b) : t ∈ Ioo 0 T :=
    ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have hy (t : ℝ) (ht : t ∈ Icc a b) : 0 < X Z (j+1) t :=
    backward_pos hμ.le hZ (ha.1.le.trans ht.1) ht.2 hb.2 _ htip
  have hu (t : ℝ) (ht : t ∈ Icc a b) : 0 < X Z (j+2) t :=
    backward_pos hμ.le hZ (ha.1.le.trans ht.1) ht.2 hb.2 _
      (W.pred hμ hZ hB0 (j := j+2) hj')
  have hq (t : ℝ) (ht : t ∈ Icc a b) : μ*E (j+2) t < E (j+1) t := by
    rw [H.peel (j+1)]
    exact lt_add_of_pos_left _ (sq_pos_of_pos (hy t ht))
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : 2*X Z j t*(X Z (j+1) t)^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (forward_nonpos hμ.le hZ ha.1.le ht.1.le (hint ht).2 j hflip)) (sq_nonneg _)
  have hF (t : ℝ) (ht : t ∈ Ioo a b) : E (j+2) t ≤ (X Z (j+2) t)^2+C^2 := by
    have h0 := ha.1.le.trans ht.1.le
    have hco := H.cold (j+4) t fun k hk =>
      W.cold hμ.le hZ (show N ≤ j+4 by omega) hk ⟨h0,ht.2.le.trans (W.right _ hj').le⟩
    have hv := (W.high _ hj').cap t ⟨h0,ht.2.le⟩
    have hp := backward_pos hμ.le hZ h0 ht.2.le hb.2 (j+3)
      (hB0.trans_eq (W.high _ hj').eqn.symm)
    rw [H.peel (j+2),H.peel (j+3)]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ hp.le hv 2)
        (mul_le_mul_of_nonneg_left hco hμ.le)) hμ.le).trans hBC) _
  have hang := phase_exposure hμ hab.le hC.le (H.cc ha.1.le hb.2 (j+2)) (H.cc ha.1.le hb.2 (j+1))
    (X_cont hZ ha.1.le hb.2 (j+2)) (fun t ht => H.pos hμ.le _ _ (hu t ht)) hq
    (y := X Z (j+1)) (fun t ht => H.der (j+1) _ (hint ht)) (fun t ht => H.der j _ (hint ht))
    hd (fun t ht => (hy t (Ioo_subset_Icc_self ht)).le)
    (fun t ht => (hu t (Ioo_subset_Icc_self ht)).le) (fun t _ => (H.peel _ t).le) hF
  have hlim : (b-a)*C < 1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hb.2.le a) hC.le).trans_lt (W.near _ hj')
  have h := X_amp hμ.le hZ ha.1.le hab.le hb.2 (j+2)
  have h1 : X Z (j+3) a = 1 := (W.low _ hj').eqn
  have h2 : X Z (j+3) b = B := (W.high _ hj').eqn
  rw [h1,h2,one_mul,hB,Real.exp_le_exp] at h
  linarith only [h,hang,hlim]

theorem propagate (hμ : 0 < μ) (hm : μ ≤ 1) (hZ : IsPreterminalSolution μ T Z)
    (W : Windows T B C K Z h s N) (H : SuffixLaw μ T Z E) (R : Records T Z)
    (hB : B = Real.exp (π/(2*√μ)+1)) (hC : 0 < C)
    (hBC : μ*(B^2+μ*(1-μ)⁻¹) ≤ C^2) (j : ℕ) (hj : N ≤ j) :
    0 < X Z j (h (j+3)) := by
  by_contra! hh
  have hf (k : ℕ) (hk : j ≤ k) : X Z k (h (k+3)) ≤ 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact hh
    | succ k hk ih =>
      have hp := sign_step hμ hZ W H hB hC hBC (hj.trans hk) ih
      exact forward_nonpos hμ.le hZ (W.high (k+3) (by omega)).time.1.le
        (W.right (k+3) (by omega)).le (W.low (k+4) (by omega)).time.2 _ hp
  refine no_ordered_records hμ hm hZ (hB.symm ▸ Real.exp_pos _) W R (j+1) ?_
  intro k hk
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  exact sign_step hμ hZ W H hB hC hBC (by omega) (hf l (by omega))

end Obukhov.Astra
