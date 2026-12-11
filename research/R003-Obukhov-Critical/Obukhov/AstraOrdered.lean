import Obukhov.AstraMax

open Filter Set MeasureTheory
open scoped Topology Real Interval
noncomputable section
namespace Obukhov.Astra

variable {μ T B C K : ℝ} {Z : ℝ → L2} {h s : ℕ → ℝ} {N : ℕ}

/- If the predecessor two sites back has already changed sign at each
large fixed hit, four consecutive sites exclude any new large record. -/
set_option maxHeartbeats 950000 in
theorem no_ordered_records (hμ : 0 < μ) (hm : μ ≤ 1) (hZ : IsPreterminalSolution μ T Z)
    (hB : 0 < B) (W : Windows T B C K Z h s N) (hR : Records T Z)
    (L : ℕ) (hflip : ∀ k ≥ L, X Z k (s (k+2)) ≤ 0) : False := by
  let c := √(3*μ)/2
  let A := 2/√μ
  let D := durationBound μ c A
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨j,hj,r,hr,hlarge,hbound⟩ :=
    hR (max L N+4) (max (2*B) (2*(B*Real.exp D)))
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k+4 := ⟨j-4,by omega⟩
  let M := X Z (k+4) r
  have hBM : 2*B < M := (max_lt_iff.mp hlarge).1
  have hM : 0 < M := by linarith only [hB,hBM]
  let p := s (k+2)
  let l := s (k+4)
  have hp : p ∈ Ioo 0 T := (W.high _ (by omega : N ≤ k+2)).time
  have hl : l ∈ Ioo 0 T := (W.high _ (by omega : N ≤ k+4)).time
  have hpl : p ≤ l := ((W.sstep (k+2) (by omega)).trans (W.sstep (k+3) (by omega))).le
  have hlin : X Z (k+4) l = B := (W.high _ (by omega : N ≤ k+4)).eqn
  have hlr : l < r := by
    by_contra! h
    have hu : M ≤ B := (W.high (k+4) (by omega)).cap r ⟨hr.1,h⟩
    linarith only [hu,hB,hBM]
  have hr0 := hl.1.trans hlr
  let z := fun t => -X Z (k+1) t
  let w := fun t => -X Z (k+2) t
  let a := X Z (k+3)
  let b := X Z (k+4)
  have hmA : 0 ≤ a r := by
    have hh := left_slope hr0 (X_der hZ ⟨hr0,hr.2⟩ (k+3))
      (show IsMaxOn b (Icc 0 r) r from fun t ht => hbound (k+4) t ht)
    exact nonneg_of_mul_nonneg_left
      ((mul_nonneg hμ.le (sq_nonneg _)).trans (sub_nonneg.mp hh)) hM
  have ha0 (t : ℝ) (ht : t ∈ Icc p r) : 0 ≤ a t := by
    have hh := X_amp hμ.le hZ (hp.1.le.trans ht.1) ht.2 hr.2 (k+2)
    exact nonneg_of_mul_nonneg_left (hmA.trans hh) (Real.exp_pos _)
  have hcap : ∀ t ∈ Icc p r, z t ≤ A*M ∧ w t ≤ A*M :=
    older_cap hμ hm hZ hp.1.le hr.2 hM (hflip k (by omega))
      (W.pred hμ hZ hB (j := k+1) (by omega)).le
      (hB.le.trans_eq (W.high (k+2) (by omega)).eqn.symm)
      (ha0 p (left_mem_Icc.mpr (hpl.trans hlr.le))) hM hbound
  have hw0 (t : ℝ) (ht : t ∈ Icc l r) : 0 ≤ w t :=
    neg_nonneg.mpr (forward_nonpos hμ.le hZ hl.1.le ht.1 (ht.2.trans_lt hr.2)
      (k+2) (hflip (k+2) (by omega)))
  have hb0 (t : ℝ) (ht : t ∈ Icc l r) : 0 < b t :=
    backward_pos hμ.le hZ (hl.1.le.trans ht.1) ht.2 hr.2 _ hM
  have hd (t : ℝ) (ht : t ∈ Ioo l r) :
      HasDerivAt a (-w t*a t-μ*(b t)^2) t := by
    simpa only [a,b,w,neg_neg] using
      X_der hZ ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩ (k+2)
  have hd' (t : ℝ) (ht : t ∈ Ioo l r) :
      HasDerivAt w (μ*(a t)^2-z t*w t) t := by
    convert (X_der hZ ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩ (k+1)).neg using 1
    dsimp [a,z,w]
    ring
  have hcont := X_cont hZ hl.1.le hr.2
  have he : AntitoneOn (fun t => (a t)^2+μ*(b t)^2) (Icc l r) := by
    apply anti (((hcont (k+3)).pow 2).add (continuousOn_const.mul ((hcont (k+4)).pow 2)))
      (fun t ht => pair_derivative (hd t ht)
        (X_der hZ ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩ (k+3)))
    intro t ht
    have hw := hw0 t (Ioo_subset_Icc_self ht)
    have hb := hb0 t (Ioo_subset_Icc_self ht)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hw) (sq_nonneg _)).trans (by positivity))
  obtain ⟨q,hq,hqM,hqbefore⟩ := first hlr.le (hcont (k+4))
    (hlin.trans_lt (show B < M/2 by linarith only [hBM]))
    (show M/2 < M by linarith only [hM])
  have hdriver (t : ℝ) (ht : t ∈ Icc l q) : c*M ≤ a t := by
    have ht' : t ∈ Icc l r := ⟨ht.1,ht.2.trans hq.2.le⟩
    have hp' : t ∈ Icc p r := ⟨hpl.trans ht.1,ht'.2⟩
    have hh : b t ≤ M/2 := by
      rcases ht.2.eq_or_lt with h | h
      · rw [h]
        exact hqM.le
      · exact (hqbefore t ⟨ht.1,h⟩).le
    exact large_driver hμ (ha0 t hp') (hb0 t ht').le hh
      ((le_add_of_nonneg_left (sq_nonneg (a r))).trans
        (he ht' (right_mem_Icc.mpr hlr.le) ht'.2))
  have hsub : Icc l q ⊆ Icc l r := Icc_subset_Icc_right hq.2.le
  have hsub' : Ioo l q ⊆ Ioo l r := Ioo_subset_Ioo_right hq.2.le
  have hq' : q ∈ Icc p r := ⟨hpl.trans hq.1.le,hq.2.le⟩
  have htime : M*(q-l) ≤ D :=
    hot_duration hμ hc hA hM hq.1.le ((hcont (k+2)).neg.mono hsub)
      ((hcont (k+3)).mono hsub) (fun t ht => hd' t (hsub' ht))
      (fun t ht => hd t (hsub' ht)) (fun t ht => hw0 t (hsub ht)) hdriver
      (fun t ht => (hcap t ⟨hpl.trans ht.1,(hsub ht).2⟩).1) (hcap _ hq').2
      (hbound _ _ ⟨hl.1.le,hlr.le⟩)
  have hload : (∫ t in l..q, a t) ≤ D := by
    rw [mul_comm] at htime
    exact (integral_upper hq.1.le ((hcont (k+3)).mono hsub)
      (fun t ht => hbound _ t ⟨hl.1.le.trans ht.1,(hsub ht).2⟩)).trans htime
  have h := X_amp hμ.le hZ hl.1.le hq.1.le (hq.2.trans hr.2) (k+3)
  rw [hqM,hlin] at h
  have hlast := h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hload) hB.le)
  have hbig : 2*(B*Real.exp D) < M := (max_lt_iff.mp hlarge).2
  linarith only [hlast,hbig]

end Obukhov.Astra
