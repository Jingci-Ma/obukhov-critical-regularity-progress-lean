import Obukhov.Exposure
import Mathlib.Analysis.PSeries

/-!
# An obstruction to discarding the damping term

For the undamped scalar comparison system `y₀ = 1`, `y'_{n+1} = y_n y_{n+1}`
with positive algebraic initial data `y_n(0) ≥ 1/(n+1)`, no uniform coordinate
bound persists through the finite interval `[0,12]`. This is an obstruction
to proving Obukhov regularity by the undamped upper comparison alone; it is
not a blow-up theorem for the Obukhov model.
-/

open Set
noncomputable section
namespace Obukhov
namespace Undamped

private lemma coordinate_growth {a b L : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt v (u t * v t) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, 0 ≤ v t) (hu : ∀ t ∈ Icc a b, L ≤ u t) :
    v a * Real.exp (L * (b - a)) ≤ v b := by
  have hvc : ContinuousOn v (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have h := le_mul_exp_integral_Icc (y := fun t => -v t) (b := fun _ => L)
    (y' := fun t => -(u t * v t)) (a := a) (T := b)
    continuous_const hvc.neg
    (fun t ht => ((hd t (Ico_subset_Icc_self ht)).neg).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      have htc := Ico_subset_Icc_self ht
      have hk := mul_le_mul_of_nonneg_right (hu t htc) (hv t htc)
      linarith)
    b (right_mem_Icc.2 hab)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) L] at h
  linarith

private def hitTime (n : ℕ) : ℝ := 12 - (4 * (n : ℝ) + 12) / (2 : ℝ) ^ n

private lemma hitTime_zero : hitTime 0 = 0 := by norm_num [hitTime]

private lemma hitTime_step (n : ℕ) :
    hitTime (n + 1) - hitTime n = 2 * ((n : ℝ) + 2) / (2 : ℝ) ^ n := by
  simp only [hitTime, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

private lemma hitTime_nonneg : ∀ n : ℕ, 0 ≤ hitTime n
  | 0 => by rw [hitTime_zero]
  | n + 1 => by
    have hstep := hitTime_step n
    have hr : 0 ≤ 2 * ((n : ℝ) + 2) / (2 : ℝ) ^ n := by positivity
    linarith [hitTime_nonneg n]

private lemma hitTime_lt (n : ℕ) : hitTime n < 12 := by
  unfold hitTime
  have h : 0 < (4 * (n : ℝ) + 12) / (2 : ℝ) ^ n := by positivity
  linarith

private lemma exp_doubling (n : ℕ) :
    (2 : ℝ) ^ (n + 1) ≤ (1 / ((n : ℝ) + 2)) * Real.exp (2 * ((n : ℝ) + 2)) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (n + 1) ≤ Real.exp ((n : ℝ) + 1) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he (n + 1)
    rw [← Real.exp_nat_mul] at hp
    simpa using hp
  have hlin : (n : ℝ) + 2 ≤ Real.exp ((n : ℝ) + 3) := by
    have := Real.add_one_le_exp ((n : ℝ) + 3)
    linarith
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hm := mul_le_mul hpow hlin hden.le (Real.exp_pos _).le
  rw [← Real.exp_add] at hm
  have hsum : (n : ℝ) + 1 + ((n : ℝ) + 3) = 2 * ((n : ℝ) + 2) := by ring
  rw [hsum] at hm
  rw [one_div_mul_eq_div]
  exact (le_div_iff₀ hden).mpr hm

/-- The undamped scalar majorant reaches a dyadically growing sequence of peaks
at explicitly bounded times. This requires neither an infinite-dimensional
solution nor an assumption that the scalar coordinates form an ℓ² trajectory. -/
theorem majorant_peak (y : ℕ → ℝ → ℝ)
    (hy0 : ∀ t ∈ Icc (0 : ℝ) 12, y 0 t = 1)
    (hyc : ∀ n, ContinuousOn (y n) (Icc 0 12))
    (hy' : ∀ n t, t ∈ Icc (0 : ℝ) 12 →
      HasDerivWithinAt (y (n + 1)) (y n t * y (n + 1) t) (Icc 0 12) t)
    (hyinit : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ y n 0) :
    ∀ n : ℕ, ∃ t ∈ Ico (0 : ℝ) 12, (2 : ℝ) ^ n ≤ y n t := by
  have hinit (n : ℕ) : 0 < y n 0 :=
    lt_of_lt_of_le (by positivity) (hyinit n)
  have hpos : ∀ n t, t ∈ Icc (0 : ℝ) 12 → 0 < y n t := by
    intro n t ht
    cases n with
    | zero => rw [hy0 t ht]; norm_num
    | succ n =>
      let hT : (0 : ℝ) ≤ 12 := by norm_num
      let b := fun s => y n (pclamp hT s)
      have hbc : Continuous b :=
        (hyc n).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
          (fun u => (projIcc 0 12 hT u).2)
      have h := le_mul_exp_integral (y := fun s => -y (n + 1) s) (b := b)
        (y' := fun s => -(y n s * y (n + 1) s)) hbc (hyc (n + 1)).neg
        (fun s hs => ((hy' n s (Ico_subset_Icc_self hs)).neg).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hs))
        (fun s hs => by
          dsimp [b]
          rw [pclamp_of_mem hT (Ico_subset_Icc_self hs)]
          ring_nf
          rfl)
        t ht
      have hp := mul_pos (hinit (n + 1)) (Real.exp_pos (∫ x in (0 : ℝ)..t, b x))
      linarith
  have hend (n : ℕ) : hitTime n ∈ Icc (0 : ℝ) 12 :=
    ⟨hitTime_nonneg n, (hitTime_lt n).le⟩
  have hmono (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 12) :
      y n a ≤ y n b := by
    cases n with
    | zero => rw [hy0 a ⟨ha, hab.trans hb⟩, hy0 b ⟨ha.trans hab, hb⟩]
    | succ n =>
      have h := coordinate_growth (L := 0) hab (u := y n) (v := y (n + 1))
        (fun t ht => (hy' n t ⟨ha.trans ht.1, ht.2.trans hb⟩).mono
          (fun _ hm => ⟨ha.trans hm.1, hm.2.trans hb⟩))
        (fun t ht => (hpos _ t ⟨ha.trans ht.1, ht.2.trans hb⟩).le)
        (fun t ht => (hpos _ t ⟨ha.trans ht.1, ht.2.trans hb⟩).le)
      simpa using h
  have hpeak : ∀ n : ℕ, (2 : ℝ) ^ n ≤ y n (hitTime n) := by
    intro n
    induction n with
    | zero => rw [hy0 _ (hend 0)]; norm_num
    | succ n ih =>
      have hab : hitTime n ≤ hitTime (n + 1) := by
        have hstep := hitTime_step n
        have hr : 0 ≤ 2 * ((n : ℝ) + 2) / (2 : ℝ) ^ n := by positivity
        linarith
      have hL (t : ℝ) (ht : t ∈ Icc (hitTime n) (hitTime (n + 1))) :
          (2 : ℝ) ^ n ≤ y n t :=
        ih.trans (hmono n (hitTime n) t (hend n).1 ht.1 (ht.2.trans (hend (n + 1)).2))
      have hg := coordinate_growth (L := (2 : ℝ) ^ n) hab (u := y n) (v := y (n + 1))
        (fun t ht =>
          (hy' n t ⟨(hend n).1.trans ht.1, ht.2.trans (hend (n + 1)).2⟩).mono
            (fun _ hm => ⟨(hend n).1.trans hm.1, hm.2.trans (hend (n + 1)).2⟩))
        (fun t ht => (hpos _ t ⟨(hend n).1.trans ht.1, ht.2.trans (hend (n + 1)).2⟩).le)
        hL
      have hExp : (2 : ℝ) ^ n * (hitTime (n + 1) - hitTime n) = 2 * ((n : ℝ) + 2) := by
        rw [hitTime_step]
        field_simp
      rw [hExp] at hg
      have hi : 1 / ((n : ℝ) + 2) ≤ y (n + 1) (hitTime n) := by
        have h0 := (hyinit (n + 1)).trans (hmono (n + 1) 0 (hitTime n) le_rfl (hend n).1 (hend n).2)
        convert h0 using 1; push_cast; ring
      exact (exp_doubling n).trans
        ((mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans hg)
  exact fun n => ⟨hitTime n, ⟨(hend n).1, hitTime_lt n⟩, hpeak n⟩

/-- Even for algebraic lower initial data, the undamped comparison model has no
uniformly bounded scalar-coordinate solution through time 12. -/
theorem majorant_not_bounded (y : ℕ → ℝ → ℝ)
    (hy0 : ∀ t ∈ Icc (0 : ℝ) 12, y 0 t = 1)
    (hyc : ∀ n, ContinuousOn (y n) (Icc 0 12))
    (hy' : ∀ n t, t ∈ Icc (0 : ℝ) 12 →
      HasDerivWithinAt (y (n + 1)) (y n t * y (n + 1) t) (Icc 0 12) t)
    (hyinit : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ y n 0)
    (M : ℝ) :
    ∃ n t, t ∈ Ico (0 : ℝ) 12 ∧ M < y n t := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨t, ht, hpeak⟩ := majorant_peak y hy0 hyc hy' hyinit n
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact ⟨n, t, ht, (hn.trans_le hpow).trans_le hpeak⟩


/-- The exact scalar trajectory with initial magnitudes `(n+1)⁻¹`. -/
def algebraicSample : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => (1 / ((n : ℝ) + 2)) *
      Real.exp (∫ s in (0 : ℝ)..t, algebraicSample n s)

private lemma algebraicSample_continuous : ∀ n, Continuous (algebraicSample n)
  | 0 => continuous_const
  | n + 1 => by
    exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_primitive' (algebraicSample_continuous n) 0))

private lemma algebraicSample_zero (n : ℕ) :
    algebraicSample n 0 = 1 / ((n : ℝ) + 1) := by
  cases n with
  | zero => norm_num [algebraicSample]
  | succ n =>
    simp [algebraicSample, Nat.cast_add, add_assoc]
    norm_num

private lemma algebraicSample_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (algebraicSample (n + 1))
      (algebraicSample n t * algebraicSample (n + 1) t) t := by
  have hp := ((algebraicSample_continuous n).integral_hasStrictDerivAt 0 t).hasDerivAt
  have he := hp.exp.const_mul (1 / ((n : ℝ) + 2))
  convert he using 1
  calc
    _ = algebraicSample n t * ((1 / ((n : ℝ) + 2)) *
        Real.exp (∫ s in (0 : ℝ)..t, algebraicSample n s)) := rfl
    _ = _ := by ring


/-- Although the later scalar trajectory cannot be assembled continuously in
`ℓ²`, the sample starts from `ℓ²` data. -/
theorem algebraicSample_initial_memℓp :
    Memℓp (fun n : ℕ => algebraicSample n 0) 2 := by
  rw [memℓp_two_iff]
  have hS := (summable_nat_add_iff 1).2
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  refine hS.congr (fun n => ?_)
  simp [algebraicSample_zero, Nat.cast_add]

/-- An explicit everywhere-positive algebraic scalar solution becomes unbounded
across coordinates before time 12. The growth here is for the undamped comparison only. -/
theorem algebraicSample_not_bounded (M : ℝ) :
    ∃ n t, t ∈ Ico (0 : ℝ) 12 ∧ M < algebraicSample n t :=
  majorant_not_bounded algebraicSample (fun _ _ => rfl)
    (fun n => (algebraicSample_continuous n).continuousOn)
    (fun n t _ => (algebraicSample_deriv n t).hasDerivWithinAt)
    (fun n => (algebraicSample_zero n).symm.le) M

/-- The exact polynomial scalar trajectory cannot be assembled into a continuous
critical-space path up to time 12. -/
theorem algebraicSample_no_continuous_L2 :
    ¬ ∃ Z : ℝ → L2, ContinuousOn Z (Icc 0 12) ∧
      ∀ t ∈ Icc (0 : ℝ) 12, ∀ n, Z t n = algebraicSample n t := by
  rintro ⟨Z, hzc, hZ⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
  obtain ⟨n, t, ht, hn⟩ := algebraicSample_not_bounded M
  have htc := Ico_subset_Icc_self ht
  have hbound : algebraicSample n t ≤ M := by
    rw [← hZ t htc n]
    exact (le_abs_self _).trans ((abs_apply_le _ _).trans (hM t htc))
  exact (not_le_of_gt hn) hbound

end Undamped
end Obukhov
