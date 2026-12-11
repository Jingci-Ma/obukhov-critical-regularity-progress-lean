import Obukhov.FrozenAhead
import Obukhov.TypeIExclusion

/-! Close a sublinear bound on a proper compact horizon, then pass its uniform
constant to the terminal horizon. This file contains no shell-specific
quantitative improvement estimate. -/

open Set Filter
open scoped Topology
noncomputable section
namespace Obukhov

/-- A nonnegative constant satisfying the sublinear one-step bound is uniformly
bounded, independently of the original proper-horizon estimate. -/
theorem close_three_quarter_bound {C K₀ K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hstep : C ≤ max K₀ (K * C ^ (3/4 : ℝ))) :
    C ≤ max K₀ (K^4) := by
  by_cases h₀ : C ≤ K₀
  · exact h₀.trans (le_max_left _ _)
  have hx : 0 < Real.sqrt (Real.sqrt C) ∨ C=0 := by
    rcases eq_or_lt_of_le hC with hzero | hpos
    · exact Or.inr hzero.symm
    · exact Or.inl (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos))
  rcases hx with hx | rfl
  · have hsub : C ≤ K*C^(3/4:ℝ) := (le_max_iff.mp hstep).resolve_left h₀
    let x := Real.sqrt (Real.sqrt C)
    have hfour : x^4 = C := by
      dsimp [x]
      rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hC]
    have hthree : x^3 = C^(3/4:ℝ) := by
      dsimp [x]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hC,
        ← Real.rpow_natCast, ← Real.rpow_mul hC]
      norm_num
    have h := hsub
    rw [← hthree, ← hfour] at h
    have hk : x ≤ K := by
      apply (mul_le_mul_iff_right₀ (pow_pos hx 3)).mp
      convert h using 1
      ring
    exact ((hfour.symm.le).trans (pow_le_pow_left₀ hx.le hk 4)).trans (le_max_right _ _)
  · exact (pow_nonneg hK _).trans (le_max_right _ _)


/-- The square-root expression furnished by the midpoint estimate is the
three-quarter feedback power used by the scalar closure. -/
theorem sqrt_mul_sqrt_sqrt_eq_three_quarter {C : ℝ} (hC : 0 ≤ C) :
    Real.sqrt C * Real.sqrt (Real.sqrt C) = C^(3/4:ℝ) := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hC, ← Real.rpow_add_of_nonneg hC (by norm_num) (by norm_num)]
  norm_num

/-- An imposed lower bound of one on the old constant is absorbed in the fixed
part of the feedback estimate. -/
theorem max_unit_three_quarter_bound {C K₀ K : ℝ} :
    max K₀ (K * (max 1 C)^(3/4:ℝ)) ≤ max (max K₀ K) (K*C^(3/4:ℝ)) := by
  by_cases hc : C ≤ 1
  · rw [max_eq_left hc, Real.one_rpow, mul_one]
    exact le_max_left _ _
  · rw [max_eq_right (not_le.mp hc).le]
    exact max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)

/-- Generic supremum formulation. The finite initial bound can be arbitrarily
large; the feedback estimate closes it to a fixed constant. -/
theorem close_three_quarter_sup {ι : Type*} [Nonempty ι] {f : ι → ℝ} {K₀ K : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hb : BddAbove (range f)) (hK : 0 ≤ K)
    (hstep : ∀ i, f i ≤ max K₀ (K * sSup (range f) ^ (3/4 : ℝ))) :
    ∀ i, f i ≤ max K₀ (K^4) := by
  have hmem := range_nonempty f
  have hS : 0 ≤ sSup (range f) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hf i).trans (le_csSup hb (mem_range_self i))
  have hSup : sSup (range f) ≤ max K₀ (K * sSup (range f) ^ (3/4 : ℝ)) :=
    csSup_le hmem (by rintro _ ⟨i,rfl⟩; exact hstep i)
  exact fun i => (le_csSup hb (mem_range_self i)).trans (close_three_quarter_bound hS hK hSup)

/-- Patch any cone estimate outside the cone using a global cap. The positive
base may be larger than one outside the cone; monotonicity in the base removes
that issue. -/
theorem patch_power_bound_outside_cone {x y C B η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hβ : 0 ≤ β) (hβ2 : β ≤ 2) (hB : 0 ≤ B) (hcap : y ≤ B) (hx : 0 < x)
    (hcone : x < η → y ≤ C*x^β) : y ≤ max C (B/η^2)*x^β := by
  by_cases h : x < η
  · exact (hcone h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _))
  have hbase : η^2 ≤ x^β := by
    calc
      η^2 = η^(2:ℝ) := by norm_num
      _ ≤ η^β := Real.rpow_le_rpow_of_exponent_ge hη hη1 hβ2
      _ ≤ x^β := Real.rpow_le_rpow hη.le (not_lt.mp h) hβ
  have hden : 0 < η^2 := by positivity
  have hdiv : 0 ≤ B/η^2 := div_nonneg hB hden.le
  refine hcap.trans ?_
  calc
    B = (B/η^2)*η^2 := by field_simp
    _ ≤ (B/η^2)*x^β := mul_le_mul_of_nonneg_left hbase hdiv
    _ ≤ max C (B/η^2)*x^β :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)

/-- The normalized proper-horizon quantity. This is exactly the physical tail
divided by the square of its cone variable, since the geometric factors cancel. -/
def properConeTail (μ S : ℝ) (Z : ℝ → L2) (t : ℝ) (j : ℕ) : ℝ :=
  (S-t)^2*frozenTailEnergy μ j (Z t)

private lemma frozenTail_le_critical_sq {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : ℕ) (z : L2) : frozenTailEnergy μ j z ≤ ‖z‖^2 := by
  have h := (summable_sq z).sum_add_tsum_nat_add j
  have hq : 0 ≤ ∑ i ∈ Finset.range j, (z i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [norm_sq_eq_tsum]
  have ht := frozenTailEnergy_le_critical_tail hμ hμ1 j z
  simp only [Nat.add_comm j] at ht
  linarith only [h,hq,ht]

/-- The proper-horizon supremum is finite as soon as the critical solution is
continuous on the compact proper interval. -/
theorem proper_cone_tail_bddAbove {μ s S : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : ContinuousOn Z (Icc s S)) :
    BddAbove (range (fun p : {t : ℝ // t ∈ Ico s S} × ℕ =>
      properConeTail μ S Z p.1 p.2)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  refine ⟨(S-s)^2*L^2,?_⟩
  rintro _ ⟨⟨⟨t,ht⟩,j⟩,rfl⟩
  have ht' : t ∈ Icc s S := Ico_subset_Icc_self ht
  have hn : ‖Z t‖ ≤ L := (hB t ht').trans (le_max_left _ _)
  have htail := (frozenTail_le_critical_sq hμ hμ1 j (Z t)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have ht0 : 0 ≤ S-t := sub_nonneg.mpr ht'.2
  have htS : S-t ≤ S-s := sub_le_sub_left ht.1 S
  exact (mul_le_mul_of_nonneg_left htail (sq_nonneg (S-t))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 htS 2) (sq_nonneg L))


/-- The proper-horizon normalized supremum over every shell and proper time. -/
def properConeSup (μ s S : ℝ) (Z : ℝ → L2) : ℝ :=
  sSup (range (fun p : {t : ℝ // t ∈ Ico s S} × ℕ =>
    properConeTail μ S Z p.1 p.2))

private lemma properConeTail_nonneg {μ S : ℝ} (hμ : 0 ≤ μ)
    (Z : ℝ → L2) (t : ℝ) (j : ℕ) : 0 ≤ properConeTail μ S Z t j := by
  unfold properConeTail frozenTailEnergy
  positivity

/-- At each proper horizon the finite nonnegative supremum controls all shells. -/
theorem proper_cone_sup_controls {μ s S : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hs : s < S) {Z : ℝ → L2} (hZ : ContinuousOn Z (Icc s S)) :
    0 ≤ properConeSup μ s S Z ∧
      ∀ t ∈ Ico s S, ∀ j, properConeTail μ S Z t j ≤ properConeSup μ s S Z := by
  have hB := proper_cone_tail_bddAbove hμ hμ1 hZ
  have hctrl : ∀ t ∈ Ico s S, ∀ j, properConeTail μ S Z t j ≤ properConeSup μ s S Z := by
    intro t ht k
    let p : {t : ℝ // t ∈ Ico s S} × ℕ := (⟨t,ht⟩,k)
    exact le_csSup hB (mem_range_self p)
  exact ⟨(properConeTail_nonneg hμ Z s 0).trans (hctrl s ⟨le_rfl, hs⟩ 0), hctrl⟩

/-- Close the concrete proper cone once the one-step feedback estimate has
been proved. The result is independent of the compact-horizon critical norm. -/
theorem close_proper_cone_step {μ s S K₀ K : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hs : s < S) (hK : 0 ≤ K)
    {Z : ℝ → L2} (hZ : ContinuousOn Z (Icc s S))
    (hstep : ∀ t ∈ Ico s S, ∀ j, properConeTail μ S Z t j ≤
      max K₀ (K * (properConeSup μ s S Z) ^ (3/4 : ℝ))) :
    ∀ t ∈ Ico s S, ∀ j, properConeTail μ S Z t j ≤ max K₀ (K^4) := by
  let A := {t : ℝ // t ∈ Ico s S} × ℕ
  haveI : Nonempty A := ⟨(⟨s,⟨le_rfl, hs⟩⟩,0)⟩
  have hb := proper_cone_tail_bddAbove hμ hμ1 hZ
  have hn (p : A) : 0 ≤ properConeTail μ S Z p.1 p.2 :=
    properConeTail_nonneg hμ Z p.1 p.2
  have hh := close_three_quarter_sup hn hb hK (fun p => hstep p.1 p.1.2 p.2)
  exact fun t ht j => hh ((⟨t,ht⟩,j):A)

/-- The ratio form and the direct normalized-tail form agree for every proper
time. No square root or division by a tail energy is needed. -/
theorem physical_tail_le_cone_iff {μ S t C : ℝ} (hμ : 0 < μ) (ht : t < S)
    (z : L2) (j : ℕ) :
    μ^j*frozenTailEnergy μ j z ≤ C*((Real.sqrt μ)^j/(S-t))^2 ↔
      (S-t)^2*frozenTailEnergy μ j z ≤ C := by
  have hτ : 0 < S-t := sub_pos.mpr ht
  have hpow : 0 < μ^j := pow_pos hμ j
  have hr : ((Real.sqrt μ)^j)^2 = μ^j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hμ.le]
  rw [div_pow, hr, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hτ)]
  rw [show μ^j*frozenTailEnergy μ j z*(S-t)^2 =
      μ^j*((S-t)^2*frozenTailEnergy μ j z) by ring, mul_comm C]
  exact mul_le_mul_iff_right₀ hpow

/-- Pass uniform quadratic cone estimates for proper horizons to the terminal
horizon, with the time and shell fixed before taking the limit. -/
theorem proper_cone_bound_to_terminal {t T v y C : ℝ} (ht : t < T)
    (h : ∀ S ∈ Ioo t T, y ≤ C*(v/(S-t))^2) :
    y ≤ C*(v/(T-t))^2 := by
  have hlim : Tendsto (fun S : ℝ => C*(v/(S-t))^2) (𝓝[<] T) (𝓝 (C*(v/(T-t))^2)) := by
    have hs : ContinuousAt (fun S : ℝ => v/(S-t)) T :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr ht.ne')
    have hh : ContinuousAt (fun S : ℝ => C*(v/(S-t))^2) T := (hs.pow 2).const_mul C
    exact hh.continuousWithinAt
  apply ge_of_tendsto hlim
  have h₁ : ∀ᶠ S in 𝓝[<] T, t < S :=
    (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ S in 𝓝[<] T, S < T := self_mem_nhdsWithin
  filter_upwards [h₁,h₂] with S hS hST
  exact h S ⟨hS,hST⟩

/-- The endpoint exponent two implies a Type-I coordinate bound. -/
theorem squared_physical_bound_yields_typeI {B C v r τ : ℝ} {j : ℕ}
    (hr : 0 < r) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hcoord : (r^j*v)^2 ≤ B) (hB : B ≤ C*(r^j/τ)^2) :
    τ*|v| ≤ Real.sqrt C := by
  have hn := hcoord.trans hB
  rw [mul_pow,div_pow,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hτ)] at hn
  have hn' : (r^j)^2 * (τ*|v|)^2 ≤ (r^j)^2 * C := by
    rw [mul_pow,sq_abs]
    nlinarith only [hn]
  have hs := (mul_le_mul_iff_right₀ (sq_pos_of_pos (pow_pos hr j))).mp
    (by simpa only [mul_comm ((r^j)^2)] using hn')
  apply le_of_sq_le_sq' (Real.sqrt_nonneg _)
  rwa [Real.sq_sqrt hC]

/-- Once a uniform proper-step estimate has been supplied, this theorem
performs the supremum closure, terminal limit, coordinate Type-I bound,
and continuation. All shell-dependent input is in `hstep`. -/
theorem extend_of_proper_cone_feedback {μ T s K₀ K : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) (hK : 0 ≤ K)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hstep : ∀ S ∈ Ioo s T, ∀ t ∈ Ico s S, ∀ j, properConeTail μ S Z t j ≤
      max K₀ (K*(properConeSup μ s S Z)^(3/4:ℝ))) :
    ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t := by
  let C : ℝ := max K₀ (K^4)
  have hC : 0 ≤ C := (pow_nonneg hK _).trans (le_max_right _ _)
  have htype (t : ℝ) (ht : t ∈ Ico s T) (j : ℕ) :
      (T-t)*negPart (Z t) j ≤ Real.sqrt C := by
    have hphys : μ^j*frozenTailEnergy μ j (Z t) ≤
        C*((Real.sqrt μ)^j/(T-t))^2 := by
      apply proper_cone_bound_to_terminal ht.2
      intro S hS
      have hsS : s < S := ht.1.trans_lt hS.1
      have hS' : S ∈ Ioo s T := ⟨hsS,hS.2⟩
      have hc : ContinuousOn Z (Icc s S) := fun u hu => ((hZ u
        ⟨hs.1.trans hu.1,hu.2.trans_lt hS.2⟩).mono
        (fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
      exact (physical_tail_le_cone_iff hμ hS.1 (Z t) j).2
        (close_proper_cone_step hμ.le hμ1.le hsS hK hc (hstep S hS') t ⟨ht.1,hS.1⟩ j)
    have htail : (Z t j)^2 ≤ frozenTailEnergy μ j (Z t) := by
      have hs₀ : Summable (fun n : ℕ => (Z t (j+n))^2) := by
        simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq (Z t))
      have hsum : Summable (fun n : ℕ => μ^n*(Z t (j+n))^2) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs₀
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ.le hμ1.le) (sq_nonneg _)).trans_eq (one_mul _)
      unfold frozenTailEnergy
      have hh := hsum.le_tsum 0 (fun n _ => mul_nonneg (pow_nonneg hμ.le _) (sq_nonneg _))
      simpa using hh
    have hr : ((Real.sqrt μ)^j)^2 = μ^j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hμ.le]
    have hcoord : ((Real.sqrt μ)^j*(Z t j))^2 ≤ μ^j*frozenTailEnergy μ j (Z t) := by
      rw [mul_pow,hr]
      exact mul_le_mul_of_nonneg_left htail (pow_nonneg hμ.le _)
    have hAbs := squared_physical_bound_yields_typeI (Real.sqrt_pos.mpr hμ)
      (sub_pos.mpr ht.2) hC hcoord hphys
    exact (mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _))
      (sub_nonneg.mpr ht.2.le)).trans hAbs
  obtain ⟨B,hB⟩ := norm_bounded_of_typeI_negPart_near_terminal hμ hμ1 hs hZ htype
  exact extend_of_preterminal_norm_bound hμ.le hμ1.le (hs.1.trans_lt hs.2) hZ hB

end Obukhov
