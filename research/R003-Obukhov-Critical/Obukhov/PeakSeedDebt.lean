import Obukhov.ExactMaximumFastFlip
import Obukhov.TerminalLateExposure
import Obukhov.FrozenAheadFlux

open Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
noncomputable section
namespace Obukhov

/-- A high normalized suffix must repay both its size and its small
initial seed by cumulative negative exposure in its predecessor.
The deficit here depends on the fixed initial data, not a tangent
profile. -/
theorem proper_cone_peak_initial_seed_debt {μ T S u M : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hu : u ∈ Ico 0 T) (huS : u < S) (hST : S ≤ T) (j : ℕ)
    (hpeak : 0 < properConeTail μ S Z u (j+1))
    (hseed : T^2*frozenTailEnergy μ (j+1) (Z 0) ≤ Real.exp (-2*M)) :
    M + Real.log (properConeTail μ S Z u (j+1))/2 ≤ negExposure Z j u := by
  let A := S-u
  let I := negExposure Z j u
  let C := properConeTail μ S Z u (j+1)
  have hA : 0 < A := sub_pos.mpr huS
  have hAT : A ≤ T := by dsimp [A]; linarith only [hST,hu.1]
  have hE : 0 ≤ frozenTailEnergy μ (j+1) (Z 0) := tsum_nonneg fun _ => by positivity
  have hfit := frozenTailEnergy_le_exposure hμ hμ1 hZ hu j
  have hscaled : C ≤ Real.exp (2*(I-M)) := by
    calc
      _ ≤ A^2*(frozenTailEnergy μ (j+1) (Z 0)*Real.exp (2*I)) :=
        mul_le_mul_of_nonneg_left hfit (sq_nonneg _)
      _ = (A^2*frozenTailEnergy μ (j+1) (Z 0))*Real.exp (2*I) := by ring
      _ ≤ (T^2*frozenTailEnergy μ (j+1) (Z 0))*Real.exp (2*I) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hAT 2) hE) (Real.exp_nonneg _)
      _ ≤ Real.exp (-2*M)*Real.exp (2*I) :=
        mul_le_mul_of_nonneg_right hseed (Real.exp_nonneg _)
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hl := Real.log_le_log hpeak hscaled
  rw [Real.log_exp] at hl
  dsimp [I,C] at hl
  linarith

/-- For a fixed critical datum the logarithmic initial-seed debt
eventually exceeds any given surcharge, uniformly in the proper
horizon and observation time. -/
theorem eventually_proper_cone_peak_initial_seed_debt {μ T M : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (hT : 0 < T) :
    ∀ᶠ j : ℕ in atTop, ∀ {S u : ℝ}, u ∈ Ico 0 T → u < S → S ≤ T →
      0 < properConeTail μ S Z u (j+1) →
      M + Real.log (properConeTail μ S Z u (j+1))/2 ≤ negExposure Z j u := by
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail
    (Z := fun _ : ℝ => Z 0) (s := 0) (S := 0) continuousOn_const
    (div_pos (Real.exp_pos (-2*M)) (sq_pos_of_pos hT))
  filter_upwards [eventually_ge_atTop J] with j hj S u hu huS hST hpeak
  refine proper_cone_peak_initial_seed_debt hμ hμ1 hZ hu huS hST j hpeak ?_
  have ht := (frozenTailEnergy_le_critical_tail hμ hμ1 (j+1) (Z 0)).trans_lt
    (hJ (j+1) (hj.trans (Nat.le_succ _)) 0 ⟨le_rfl,le_rfl⟩)
  simpa only [mul_comm] using ((le_div_iff₀ (sq_pos_of_pos hT)).1 ht.le)

/-- Keep the remaining lifetime in the seed debt. A small normalized
suffix at any proper starting time imposes a logarithmic delay cost
in addition to the logarithm of the desired cone height. -/
theorem proper_cone_peak_local_seed_debt {μ T S a u M : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u < T) (huS : u < S) (j : ℕ)
    (hpeak : 0 < properConeTail μ S Z u (j+1))
    (hseed : frozenTailEnergy μ (j+1) (Z a) ≤ Real.exp (-2*M)) :
    M + Real.log (properConeTail μ S Z u (j+1))/2 - Real.log (S-u) ≤
      ∫ t in a..u, negPart (Z t) j := by
  let A := S-u
  let I := ∫ t in a..u, negPart (Z t) j
  let C := properConeTail μ S Z u (j+1)
  have hA : 0 < A := sub_pos.mpr huS
  have hfit := frozenTailEnergy_le_late_exposure hμ hμ1 hZ ha hau hu j
  have hscaled : C ≤ A^2*Real.exp (2*(I-M)) := by
    calc
      _ ≤ A^2*(frozenTailEnergy μ (j+1) (Z a)*Real.exp (2*I)) :=
        mul_le_mul_of_nonneg_left hfit (sq_nonneg _)
      _ ≤ A^2*(Real.exp (-2*M)*Real.exp (2*I)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hseed (Real.exp_nonneg _))
          (sq_nonneg _)
      _ = _ := by rw [←Real.exp_add]; congr 2; ring
  have hl := Real.log_le_log hpeak hscaled
  rw [Real.log_mul (pow_ne_zero _ hA.ne') (Real.exp_ne_zero _),Real.log_pow,Real.log_exp] at hl
  push_cast at hl
  dsimp [I,C,A] at hl
  linarith

/-- Uniformly for every start time in a fixed proper compact interval,
sufficiently remote high cones must pay an arbitrarily large fixed
seed surcharge on top of their height and remaining-lifetime costs. -/
theorem eventually_proper_cone_peak_compact_seed_debt {μ T t₀ M : ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (h₀ : t₀ < T) :
    ∀ᶠ j : ℕ in atTop, ∀ {S a u : ℝ}, a ∈ Icc 0 t₀ → a ≤ u → u < T → u < S →
      0 < properConeTail μ S Z u (j+1) →
      M + Real.log (properConeTail μ S Z u (j+1))/2 - Real.log (S-u) ≤
        ∫ t in a..u, negPart (Z t) j := by
  have hc : ContinuousOn Z (Icc 0 t₀) := fun t ht =>
    ((hZ t ⟨ht.1,ht.2.trans_lt h₀⟩).mono
      (show Icc 0 t₀ ⊆ Ico 0 T from fun _ hw => ⟨hw.1,hw.2.trans_lt h₀⟩)).continuousWithinAt
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail hc (Real.exp_pos (-2*M))
  filter_upwards [eventually_ge_atTop J] with j hj S a u ha hau hu huS hp
  exact proper_cone_peak_local_seed_debt hμ hμ1 hZ ha.1 hau hu huS j hp
    ((frozenTailEnergy_le_critical_tail hμ hμ1 (j+1) (Z a)).trans
      (hJ (j+1) (hj.trans (Nat.le_succ _)) a ha).le)

/-- The signed predecessor dose which actually feeds the suffix.
The participation factor tells how much of the suffix is carried by
its boundary shell; raw negative exposure by itself can overcount. -/
def effectiveSuffixDose (μ : ℝ) (Z : ℝ → L2) (j : ℕ) (t : ℝ) : ℝ :=
  (-Z t j)*((Z t (j+1))^2/frozenTailEnergy μ (j+1) (Z t))

/-- Exact multiplicative history of a nonzero normalized suffix,
retaining the boundary participation instead of dropping it in
Grönwall. -/
theorem effective_suffix_dose_exact {μ T a u : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u < T) (j : ℕ)
    (hpositive : 0 < frozenTailEnergy μ (j+1) (Z u)) :
    2*(∫ t in a..u, effectiveSuffixDose μ Z j t) =
      Real.log (frozenTailEnergy μ (j+1) (Z u)) -
        Real.log (frozenTailEnergy μ (j+1) (Z a)) := by
  let E := fun t => frozenTailEnergy μ (j+1) (Z t)
  have hpos (t : ℝ) (ht : t ∈ Icc a u) : 0 < E t := by
    have hf := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ
      (ha.trans ht.1) ht.2 hu j
    exact pos_of_mul_pos_left (hpositive.trans_le hf) (Real.exp_nonneg _)
  have hc : ContinuousOn Z (Icc a u) := fun t ht =>
    ((hZ t ⟨ha.trans ht.1,ht.2.trans_lt hu⟩).mono
      (show Icc a u ⊆ Ico 0 T from fun _ hw => ⟨ha.trans hw.1,hw.2.trans_lt hu⟩)).continuousWithinAt
  have hcc (i : ℕ) : ContinuousOn (fun t => Z t i) (Icc a u) :=
    (coord i).continuous.comp_continuousOn hc
  have hEc : ContinuousOn E (Icc a u) := by
    dsimp [E]
    simp_rw [normalizedTail_eq_inner hμ.le hμ1]
    exact ((wmul _ _).continuous.comp_continuousOn hc).inner hc
  have hlog : ContinuousOn (fun t => Real.log (E t)) (Icc a u) :=
    hEc.log (fun t ht => (hpos t ht).ne')
  have hden (t : ℝ) (ht : t ∈ Icc a u) : E t ≠ 0 := (hpos t ht).ne'
  have hf : ContinuousOn (fun t => effectiveSuffixDose μ Z j t) (Icc a u) :=
    (hcc j).neg.mul (((hcc (j+1)).pow 2).div hEc hden)
  have hder (t : ℝ) (ht : t ∈ Ioo a u) :
      HasDerivAt (fun t => Real.log (E t)) (2*effectiveSuffixDose μ Z j t) t := by
    have he := frozenTailEnergy_hasDerivAt hμ.le hμ1 hZ
      ⟨ha.trans_lt ht.1,ht.2.trans hu⟩ j
    have h := he.log (hden t (Ioo_subset_Icc_self ht))
    convert h using 1
    unfold effectiveSuffixDose
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hau hlog hder
    ((continuousOn_const.mul hf).intervalIntegrable_of_Icc hau)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh

/-- The normalized peak must pay its seed debt with actual signed
boundary participation, not merely with predecessor amplitude. -/
theorem proper_cone_peak_effective_seed_debt {μ T S a u M : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u < T) (huS : u < S) (j : ℕ)
    (hpeak : 0 < properConeTail μ S Z u (j+1))
    (hseed : frozenTailEnergy μ (j+1) (Z a) ≤ Real.exp (-2*M)) :
    M + Real.log (properConeTail μ S Z u (j+1))/2 - Real.log (S-u) ≤
      ∫ t in a..u, effectiveSuffixDose μ Z j t := by
  have hA : 0 < S-u := sub_pos.mpr huS
  have hE : 0 < frozenTailEnergy μ (j+1) (Z u) :=
    pos_of_mul_pos_right hpeak (sq_nonneg _)
  have hfit := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ ha hau hu j
  have hEa : 0 < frozenTailEnergy μ (j+1) (Z a) :=
    pos_of_mul_pos_left (hE.trans_le hfit) (Real.exp_nonneg _)
  have hh := effective_suffix_dose_exact hμ hμ1 hZ ha hau hu j hE
  have hs := Real.log_le_log hEa hseed
  rw [Real.log_exp] at hs
  unfold properConeTail
  rw [Real.log_mul (pow_ne_zero _ hA.ne') hE.ne',Real.log_pow]
  push_cast
  linarith

/-- A fixed critical trajectory must pay the effective signed seed
debt from every earlier time in a fixed compact window, uniformly at
sufficiently high shells. -/
theorem eventually_proper_cone_peak_compact_effective_seed_debt {μ T t₀ M : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (h₀ : t₀ < T) :
    ∀ᶠ j : ℕ in atTop, ∀ {S a u : ℝ}, a ∈ Icc 0 t₀ → a ≤ u → u < T → u < S →
      0 < properConeTail μ S Z u (j+1) →
      M + Real.log (properConeTail μ S Z u (j+1))/2 - Real.log (S-u) ≤
        ∫ t in a..u, effectiveSuffixDose μ Z j t := by
  have hc : ContinuousOn Z (Icc 0 t₀) := fun t ht =>
    ((hZ t ⟨ht.1,ht.2.trans_lt h₀⟩).mono
      (show Icc 0 t₀ ⊆ Ico 0 T from fun _ hw => ⟨hw.1,hw.2.trans_lt h₀⟩)).continuousWithinAt
  obtain ⟨J,hJ⟩ := proper_uniform_square_tail hc (Real.exp_pos (-2*M))
  filter_upwards [eventually_ge_atTop J] with j hj S a u ha hau hu huS hp
  exact proper_cone_peak_effective_seed_debt hμ hμ1 hZ ha.1 hau hu huS j hp
    ((frozenTailEnergy_le_critical_tail hμ.le hμ1 (j+1) (Z a)).trans
      (hJ (j+1) (hj.trans (Nat.le_succ _)) a ha).le)

/-- Once the boundary shell is nonnegative, the deeper suffix can
only decrease. Any substantial effective delivery during that phase
therefore makes the deeper fraction exponentially small relative
to the full suffix. -/
theorem deeper_suffix_relatively_cold_after_effective_dose {μ T a u : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u < T) (j : ℕ)
    (hpositive : 0 < frozenTailEnergy μ (j+1) (Z u))
    (hsign : ∀ t ∈ Icc a u, 0 ≤ Z t (j+1)) :
    μ*frozenTailEnergy μ (j+2) (Z u)/frozenTailEnergy μ (j+1) (Z u) ≤
      Real.exp (-2*(∫ t in a..u, effectiveSuffixDose μ Z j t)) := by
  have hflux := frozenTailEnergy_sub_eq_integral hμ.le hμ1 hZ ha hau hu (j+1)
  have hx0 : 0 ≤ ∫ t in a..u, 2*(Z t (j+1)*(Z t (j+2))^2) :=
    intervalIntegral.integral_nonneg hau (fun t ht =>
      mul_nonneg (by norm_num) (mul_nonneg (hsign t ht) (sq_nonneg _)))
  have hx : (∫ t in a..u, -2*(Z t (j+1)*(Z t (j+2))^2)) ≤ 0 := by
    simp only [neg_mul,intervalIntegral.integral_neg]
    exact neg_nonpos.mpr hx0
  rw [←hflux] at hx
  have hdeep := sub_nonpos.mp hx
  have hp := frozenTailEnergy_peel hμ.le hμ1 (j+1) (Z a)
  have hmass : μ*frozenTailEnergy μ (j+2) (Z u) ≤ frozenTailEnergy μ (j+1) (Z a) :=
    (mul_le_mul_of_nonneg_left hdeep hμ.le).trans
      (by linarith only [hp,sq_nonneg (Z a (j+1))])
  have hfit := frozenTailEnergy_le_late_exposure hμ.le hμ1 hZ ha hau hu j
  have hEa : 0 < frozenTailEnergy μ (j+1) (Z a) :=
    pos_of_mul_pos_left (hpositive.trans_le hfit) (Real.exp_nonneg _)
  refine (div_le_div_of_nonneg_right hmass hpositive.le).trans_eq ?_
  have hh := effective_suffix_dose_exact hμ hμ1 hZ ha hau hu j hpositive
  rw [show -2*(∫ t in a..u, effectiveSuffixDose μ Z j t) =
      Real.log (frozenTailEnergy μ (j+1) (Z a)) -
        Real.log (frozenTailEnergy μ (j+1) (Z u)) by linarith only [hh],
    ←Real.log_div hEa.ne' hpositive.ne',Real.exp_log (div_pos hEa hpositive)]

end Obukhov
