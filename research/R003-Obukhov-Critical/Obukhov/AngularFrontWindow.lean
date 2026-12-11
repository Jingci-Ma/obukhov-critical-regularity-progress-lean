import Obukhov.EffectiveFrontDebt
import Obukhov.ExactConeMaxima

open Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
noncomputable section
namespace Obukhov

/-- The last lower-level hit before the first upper-level hit gives a
whole interval in the band, even for an oscillating continuous signal. -/
private theorem continuous_crossing_band {f : ℝ → ℝ} {a b d H : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (had : f a < d) (hdH : d < H) (hbH : H ≤ f b) :
    ∃ l ∈ Icc a b, ∃ u ∈ Icc l b, l < u ∧ f l = d ∧ f u = H ∧
      (∀ t ∈ Icc l u, d ≤ f t ∧ f t ≤ H) ∧
      ∀ t ∈ Ico a u, f t < H := by
  let U := Icc a b ∩ f ⁻¹' ({H} : Set ℝ)
  have hU : U.Nonempty := intermediate_value_Icc hab hc ⟨had.le.trans hdH.le,hbH⟩
  have hUc : IsCompact U := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,huMin⟩ := hUc.exists_isLeast hU
  have hue : f u = H := hu.2
  have hcu := hc.mono (Icc_subset_Icc_right hu.1.2)
  let L := Icc a u ∩ f ⁻¹' ({d} : Set ℝ)
  have hL : L.Nonempty := intermediate_value_Icc hu.1.1 hcu ⟨had.le,hue ▸ hdH.le⟩
  have hLc : IsCompact L := isCompact_Icc.of_isClosed_subset
    (hcu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨l,hl,hlMax⟩ := hLc.exists_isGreatest hL
  have hle : f l = d := hl.2
  have hlu : l < u := hl.1.2.lt_of_ne (fun he => by rw [he,hue] at hle; exact hdH.ne hle.symm)
  have hfirst (t : ℝ) (ht : t ∈ Ico a u) : f t < H := by
    by_contra! hh
    have htb := ht.2.le.trans hu.1.2
    obtain ⟨v,hv,hve⟩ := intermediate_value_Icc ht.1
      (hc.mono (Icc_subset_Icc_right htb)) ⟨had.le.trans hdH.le,hh⟩
    exact (not_lt_of_ge (huMin ⟨⟨hv.1,hv.2.trans htb⟩,hve⟩)) (hv.2.trans_lt ht.2)
  refine ⟨l,⟨hl.1.1,hl.1.2.trans hu.1.2⟩,u,⟨hlu.le,hu.1.2⟩,hlu,hle,hue,?_,hfirst⟩
  intro t ht
  have hat : a ≤ t := hl.1.1.trans ht.1
  have htb : t ≤ b := ht.2.trans hu.1.2
  constructor
  · by_contra! htD
    obtain ⟨v,hv,hve⟩ := intermediate_value_Icc ht.2
      (hcu.mono (Icc_subset_Icc_left hat)) ⟨htD.le,hue ▸ hdH.le⟩
    have hvlt : t < v := hv.1.lt_of_ne (fun he => by rw [← he] at hve; exact htD.ne hve)
    exact (not_lt_of_ge (hlMax ⟨⟨hat.trans hv.1,hv.2⟩,hve⟩)) (ht.1.trans_lt hvlt)
  · by_contra! htH
    obtain ⟨v,hv,hve⟩ := intermediate_value_Icc hat
      (hc.mono (Icc_subset_Icc_right htb)) ⟨had.le.trans hdH.le,htH.le⟩
    have hvlt : v < t := hv.2.lt_of_ne (fun he => by rw [he] at hve; exact htH.ne hve.symm)
    exact (not_lt_of_ge (huMin ⟨⟨hv.1,hv.2.trans htb⟩,hve⟩)) (hvlt.trans_le ht.2)

/-- Its normalized suffix determines the angular fraction exactly,
without a sign assumption on the first coordinate. -/
theorem normalized_suffix_angular_lower {μ T t d e : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (ht : t < T) (hd : 0 < d)
    (Z : ℝ → L2) (j : ℕ)
    (hhead : d ≤ properConeTail μ T Z t j)
    (hahead : properConeTail μ T Z t (j+1) ≤ e) :
    1-μ*e/d ≤ (Z t j)^2 / frozenTailEnergy μ j (Z t) := by
  have hA : 0 < (T-t)^2 := sq_pos_of_pos (sub_pos.mpr ht)
  have hC : 0 < properConeTail μ T Z t j := hd.trans_le hhead
  have hE : 0 < frozenTailEnergy μ j (Z t) := pos_of_mul_pos_right hC hA.le
  have hdif : properConeTail μ T Z t j - ((T-t)^2*(Z t j)^2) =
      μ*properConeTail μ T Z t (j+1) := by
    unfold properConeTail
    rw [frozenTailEnergy_peel hμ hμ1 j]
    ring
  have h0 : 0 ≤ properConeTail μ T Z t (j+1) := mul_nonneg hA.le
    ((sq_nonneg _).trans (square_coord_le_normalized_suffix hμ hμ1 (j+1) (Z t)))
  have hm : 0 ≤ μ*e/d := div_nonneg (mul_nonneg hμ (h0.trans hahead)) hd.le
  have hcomp := mul_le_mul_of_nonneg_left hhead hm
  have heq : (μ*e/d)*d = μ*e := div_mul_cancel₀ _ hd.ne'
  rw [heq] at hcomp
  have hupper := (mul_le_mul_of_nonneg_left hahead hμ).trans hcomp
  apply (le_div_iff₀ hE).2
  apply le_of_mul_le_mul_left ?_ hA
  change (T-t)^2*((1-μ*e/d)*frozenTailEnergy μ j (Z t)) ≤ (T-t)^2*(Z t j)^2
  unfold properConeTail at hdif hupper
  nlinarith only [hdif,hupper]

/-- Cross a positive normalized-energy band while the deeper suffix
remains cold. All its logarithmic growth then occurs with small
angular depletion and a successor below the prescribed upper energy. -/
theorem terminal_effective_angular_band {μ T a b d e c : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) (j : ℕ) (hd : 0 < d) (hdc : d < c)
    (hBefore : properConeTail μ T Z a (j+1) < d)
    (hAfter : c ≤ properConeTail μ T Z b (j+1))
    (hAhead : ∀ t ∈ Icc a b, properConeTail μ T Z t (j+2) ≤ e) :
    ∃ l ∈ Icc a b, ∃ u ∈ Icc l b, l < u ∧
      (∀ t ∈ Icc l u, d ≤ properConeTail μ T Z t (j+1) ∧
        properConeTail μ T Z t (j+1) ≤ c ∧
        1-μ*e/d ≤ (Z t (j+1))^2 / frozenTailEnergy μ (j+1) (Z t)) ∧
      (∫ t in l..u, effectiveSuffixDose μ Z j t - 1/(T-t)) = (Real.log c-Real.log d)/2 ∧
      properConeTail μ T Z u (j+1) = c ∧
      ∀ t ∈ Ico a u, properConeTail μ T Z t (j+1) < c := by
  have hcont : ContinuousOn Z (Icc a b) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc a b ⊆ Ico 0 T from fun _ hw => ⟨ha.trans hw.1,hw.2.trans_lt hb⟩)).continuousWithinAt
  have hc : ContinuousOn (fun t => properConeTail μ T Z t (j+1)) (Icc a b) := by
    unfold properConeTail
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((continuous_const.sub continuous_id).pow 2).continuousOn.mul
      (((wmul _ _).continuous.comp_continuousOn hcont).inner hcont)
  obtain ⟨l,hl,u,hu,hlu,hle,hue,hband,hfirst⟩ := continuous_crossing_band hab hc hBefore hdc hAfter
  refine ⟨l,hl,u,hu,hlu,fun t ht => ⟨(hband t ht).1,(hband t ht).2,?_⟩,?_,hue,hfirst⟩
  · have htB : t ∈ Icc a b := ⟨hl.1.trans ht.1,ht.2.trans hu.2⟩
    exact normalized_suffix_angular_lower hμ.le hμ1 (htB.2.trans_lt hb) hd Z (j+1)
      (hband t ht).1 (hAhead t htB)
  · have hpos : 0 < frozenTailEnergy μ (j+1) (Z u) := by
      have hh : 0 < properConeTail μ T Z u (j+1) := by rw [hue]; exact hd.trans hdc
      exact pos_of_mul_pos_right hh (sq_nonneg _)
    have he := terminal_normalized_effective_debt_exact hμ hμ1 hZ
      (ha.trans hl.1) hlu.le (hu.2.trans_lt hb) j hpos
    rw [hle,hue] at he
    linarith
/-- An affine upper clock has arbitrarily late gaps at most its
slope plus one. No bound on every individual gap is needed. -/
private theorem cofinal_short_gaps {A B : ℝ} {clock : ℕ → ℝ}
    (hlin : ∀ n, clock n ≤ A+B*(n:ℝ)) (N : ℕ) :
    ∃ n ≥ N, clock (n+1)-clock n ≤ B+1 := by
  by_contra! h
  have hs (n : ℕ) : clock N+(B+1)*(n:ℝ) ≤ clock (N+n) := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [Nat.cast_succ]
      have hstep := h (N+n) (Nat.le_add_right _ _)
      change clock N+(B+1)*((n:ℝ)+1) ≤ clock (N+n+1)
      linarith only [hn,hstep]
  obtain ⟨n,hn⟩ := exists_nat_gt (A+B*(N:ℝ)-clock N)
  have hfin := hlin (N+n)
  rw [Nat.cast_add] at hfin
  nlinarith only [hn,hs n,hfin]

/-- In any putative nonextension, arbitrarily far ordered effective
front windows contain subwindows with arbitrarily large mean excess
delivery even though the receiver's normalized amplitude is
uniformly small and its angular fraction stays as close to one as
desired. The entire deeper suffix is cold on those same subwindows. -/
theorem nonextendible_effective_front_nearly_undepleted {μ a T : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (ha : a ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t) :
    ∃ N : ℕ, ∃ α : ℕ → ℝ, StrictMono α ∧ Tendsto α atTop (𝓝 T) ∧
      (∀ i, FirstEffectiveUnitHit μ a T Z (N+i) (α i)) ∧
      ∀ (η K H : ℝ) (J : ℕ), 0 < η →
        ∃ i ≥ J, ∃ l ∈ Icc (α i) (α (i+1)), ∃ u ∈ Icc l (α (i+1)),
          l < u ∧
          (∀ t ∈ Icc l u, Z t (N+i+1) < 0 ∧
            properConeTail μ T Z t (N+i+1) ≤ η ∧
            1-η ≤ (Z t (N+i+1))^2 / frozenTailEnergy μ (N+i+1) (Z t) ∧
            properConeTail μ T Z t (N+i+2) ≤ η) ∧
          H < (∫ t in l..u, effectiveSuffixDose μ Z (N+i) t - 1/(T-t)) ∧
          K*(Real.log (T-l)-Real.log (T-u)) <
            (∫ t in l..u, effectiveSuffixDose μ Z (N+i) t - 1/(T-t)) := by
  obtain ⟨N,α,hMono,hα,hcold⟩ := nonextendible_firstEffectiveUnitHits hμ hμ1 ha hZ hNo
  refine ⟨N,α,hMono,firstEffectiveUnitHits_tendsto_terminal hμ.le hμ1.le ha hZ hα,hα,?_⟩
  intro η K H J hη
  let clock := fun i => -Real.log (T-α i)
  let B := -Real.log (Real.sqrt μ)
  let A := (N:ℝ)*B+Real.log ‖terminalPhysicalScale μ hμ1.le (Z 0)‖
  have hlin (i : ℕ) : clock i ≤ A+B*(i:ℝ) := by
    have hh := effective_unit_hit_log_clock_le_linear hμ hμ1.le hZ
      ⟨ha.1.trans (hα i).1.1,(hα i).1.2⟩ (N+i) (hα i).2.1.ge
    dsimp [clock,A,B]
    push_cast at hh
    linarith only [hh]
  let M := 1+max 0 (max H (max K 0*(B+1)))
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left (0:ℝ) (max H (max K 0*(B+1)))]
  let c := min η 1
  have hc : 0 < c := lt_min hη zero_lt_one
  let d := c*Real.exp (-2*M)
  have hd : 0 < d := mul_pos hc (Real.exp_pos _)
  have hdc : d < c := by
    dsimp [d]
    exact (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.2 (by linarith)) hc).trans_eq (mul_one _)
  have hd1 : d < 1 := hdc.trans_le (min_le_right _ _)
  have hδ : 0 < T-a := sub_pos.mpr ha.2
  have hs0 : 0 < min d (d*η) := lt_min hd (mul_pos hd hη)
  obtain ⟨P,hP⟩ := proper_uniform_square_tail (Z := fun _ : ℝ => Z a) (s := 0) (S := 0)
    continuousOn_const (div_pos hs0 (sq_pos_of_pos hδ))
  have hseed (n : ℕ) (hn : P ≤ n) : properConeTail μ T Z a n < min d (d*η) := by
    unfold properConeTail
    rw [mul_comm]
    apply (lt_div_iff₀ (sq_pos_of_pos hδ)).1
    exact (frozenTailEnergy_le_critical_tail hμ.le hμ1.le _ _).trans_lt
      (hP n hn 0 ⟨le_rfl,le_rfl⟩)
  obtain ⟨i,hi,hgap⟩ := cofinal_short_gaps hlin (max J (max P 1))
  have hsi := hα i
  have hnext := hα (i+1)
  have hbefore := (firstEffectiveUnitHit_cold hμ hμ1.le ha.1 hZ (N+i) hsi
    (α i) ⟨hsi.1.1,le_rfl⟩).trans_lt
      ((hseed (N+i+1) (by omega)).trans_le (min_le_left _ _))
  have hraw : 1 ≤ (T-α (i+1))*|Z (α (i+1)) (N+i+1)| := by
    have h := effectiveUnitLevel_le_raw hμ.le hμ1.le hnext.1.2.le Z (N+(i+1))
    rw [hnext.2.1,←Nat.add_assoc] at h
    exact h
  have hs : 1 ≤ ((T-α (i+1))*|Z (α (i+1)) (N+i+1)|)^2 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hraw 2)
  rw [mul_pow,sq_abs] at hs
  have hnextNeg : Z (α (i+1)) (N+i+1) < 0 := by
    by_contra! hn
    have hpos := square_coord_le_normalized_suffix hμ.le hμ1.le (N+(i+1)+1) (Z (α (i+1)))
    have hnon : 0 ≤ frozenTailEnergy μ (N+(i+1)+1) (Z (α (i+1))) :=
      (sq_nonneg _).trans hpos
    have hh : effectiveUnitLevel μ T Z (N+(i+1)) (α (i+1)) ≤ 0 := by
      unfold effectiveUnitLevel effectiveSuffixDose
      apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hnext.1.2.le)
      apply mul_nonpos_of_nonpos_of_nonneg _ (div_nonneg (sq_nonneg _) hnon)
      exact neg_nonpos.mpr (by simpa only [Nat.add_assoc] using hn)
    rw [hnext.2.1] at hh
    linarith only [hh]
  have hnegative (t : ℝ) (ht : t ∈ Icc (α i) (α (i+1))) : Z t (N+i+1) < 0 := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, N+i+1 = k+2 := ⟨N+i-1,by omega⟩
    have hsol (s : ℝ) (hs : s ∈ Icc t (α (i+1))) :
        HasDerivWithinAt Z (F μ (Z s)) (Icc t (α (i+1))) s :=
      (hZ s ⟨ha.1.trans (hsi.1.1.trans (ht.1.trans hs.1)),hs.2.trans_lt hnext.1.2⟩).mono
        (fun v hv => ⟨ha.1.trans (hsi.1.1.trans (ht.1.trans hv.1)),hv.2.trans_lt hnext.1.2⟩)
    by_contra! hn
    rw [hk] at hn hnextNeg
    exact (not_le_of_gt (neg_pos.mpr hnextNeg))
      ((ahead_le hμ.le ht.2 hsol k).trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (Real.exp_nonneg _)))
  have hafter : 1 ≤ properConeTail μ T Z (α (i+1)) (N+i+1) :=
    hs.trans (mul_le_mul_of_nonneg_left
      (square_coord_le_normalized_suffix hμ.le hμ1.le _ _) (sq_nonneg _))
  have hAhead (t : ℝ) (ht : t ∈ Icc (α i) (α (i+1))) :
      properConeTail μ T Z t (N+i+2) ≤ d*η :=
    (hcold i t ⟨hsi.1.1.trans ht.1,ht.2⟩).trans
      ((hseed (N+i+2) (by omega)).le.trans (min_le_right _ _))
  obtain ⟨l,hl,u,hu,hlu,hband,hdebt,_,_⟩ := terminal_effective_angular_band hμ hμ1.le
    hZ (ha.1.trans hsi.1.1) (hMono.monotone (Nat.le_succ _)) hnext.1.2
    (N+i) hd hdc hbefore ((min_le_right _ _).trans hafter) hAhead
  have heq : (Real.log c-Real.log d)/2 = M := by
    change (Real.log c-Real.log (c*Real.exp (-2*M)))/2 = M
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [heq] at hdebt
  have hB : max K 0*(B+1) < M := by
    dsimp [M]
    linarith [le_max_right H (max K 0*(B+1)),
      le_max_right (0:ℝ) (max H (max K 0*(B+1)))]
  have hH : H < M := by
    dsimp [M]
    linarith [le_max_left H (max K 0*(B+1)),
      le_max_right (0:ℝ) (max H (max K 0*(B+1)))]
  have htime : 0 ≤ Real.log (T-l)-Real.log (T-u) :=
    sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr (hu.2.trans_lt hnext.1.2))
      (sub_le_sub_left hlu.le T))
  have htime' : Real.log (T-l)-Real.log (T-u) ≤ B+1 := by
    have hleft := Real.log_le_log (sub_pos.mpr (hl.2.trans_lt hnext.1.2))
      (sub_le_sub_left hl.1 T)
    have hright := Real.log_le_log (sub_pos.mpr hnext.1.2) (sub_le_sub_left hu.2 T)
    dsimp [clock] at hgap
    linarith only [hgap,hleft,hright]
  refine ⟨i,(le_max_left _ _).trans hi,l,hl,u,hu,hlu,?_,hdebt ▸ hH,?_⟩
  · intro t ht
    have hAng : μ*(d*η)/d ≤ η := by
      rw [mul_comm d η,←mul_assoc,mul_div_cancel_right₀ _ hd.ne']
      exact mul_le_of_le_one_left hη.le hμ1.le
    exact ⟨hnegative t ⟨hl.1.trans ht.1,ht.2.trans hu.2⟩, (hband t ht).2.1.trans (min_le_left _ _),
      (sub_le_sub_left hAng 1).trans (hband t ht).2.2,
      (hAhead t ⟨hl.1.trans ht.1,ht.2.trans hu.2⟩).trans
        (mul_le_of_le_one_left hη.le hd1.le)⟩
  · rw [hdebt]
    exact ((mul_le_mul_of_nonneg_right (le_max_left K 0) htime).trans
      (mul_le_mul_of_nonneg_left htime' (le_max_right K 0))).trans_lt hB

end Obukhov
