import Obukhov.QuadraticValley

/-!
# Persistence of ordinary negative tails on intervals of existence

A short-time tail bound iterates over finitely many subintervals. This implies
quadratically small coordinate changes relative to the neighboring initial
tail supremum, uniformly on the whole compact interval of existence. Ordinary
negative polynomial tails therefore cannot acquire arbitrarily far-out
nonnegative coordinates at any such time. This is not an endpoint extension
result: the bound depends on the solution norm on the interval.
-/
open Set
noncomputable section
namespace Obukhov

/-- Finite iteration of the short-time tail bound, with the coefficient
`2^m` and the number of subdivisions `m` explicit. -/
theorem iterated_tail_bound {μ d M A : ℝ} {Z : ℝ → L2} (m k : ℕ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hdM : 4 * M * d ≤ 1)
    (hZ : ∀ t ∈ Icc 0 ((m : ℝ) * d),
      HasDerivWithinAt Z (F μ (Z t)) (Icc 0 ((m : ℝ) * d)) t)
    (habs : ∀ t ∈ Icc 0 ((m : ℝ) * d), ∀ n, |Z t n| ≤ M)
    (hA : ∀ n ≥ k, |Z 0 n| ≤ A) :
    ∀ t ∈ Icc 0 ((m : ℝ) * d), ∀ n ≥ k, |Z t n| ≤ (2 : ℝ) ^ m * A := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA k le_rfl)
  have hind : ∀ i ≤ m, ∀ t ∈ Icc 0 ((i : ℝ) * d), ∀ n ≥ k,
      |Z t n| ≤ (2 : ℝ) ^ i * A := by
    intro i
    induction i with
    | zero =>
      intro _ t ht n hn
      have heq : t = 0 := by
        have h := ht.2
        norm_num at h
        linarith [ht.1]
      simpa [heq] using hA n hn
    | succ i ih =>
      intro him t ht n hn
      have him' : i ≤ m := by omega
      let s : ℝ := (i : ℝ) * d
      have hs0 : 0 ≤ s := by dsimp [s]; positivity
      have hsd : s + d = ((i + 1 : ℕ) : ℝ) * d := by
        dsimp [s]
        push_cast
        ring
      by_cases hts : t ≤ s
      · have h := ih him' t ⟨ht.1, hts⟩ n hn
        refine h.trans ?_
        rw [pow_succ]
        linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i) hA0]
      have hmaps : MapsTo (fun u : ℝ => u + s) (Icc 0 d) (Icc 0 ((m : ℝ) * d)) := by
        intro u hu
        have hi : (((i + 1 : ℕ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast him
        refine ⟨add_nonneg hu.1 hs0, ?_⟩
        calc
          u + s ≤ d + s := add_le_add_right hu.2 s
          _ = ((i + 1 : ℕ) : ℝ) * d := by rw [add_comm, hsd]
          _ ≤ (m : ℝ) * d := mul_le_mul_of_nonneg_right hi hd
      let W := fun u : ℝ => Z (u + s)
      have hW : ∀ u ∈ Icc 0 d, HasDerivWithinAt W (F μ (W u)) (Icc 0 d) u := by
        intro u hu
        have hshift : HasDerivWithinAt (fun v : ℝ => v + s) 1 (Icc 0 d) u :=
          (hasDerivWithinAt_id u _).add_const s
        simpa [W, Function.comp_def] using (hZ (u + s) (hmaps hu)).scomp u hshift hmaps
      have hW0 : ∀ j ≥ k, |W 0 j| ≤ (2 : ℝ) ^ i * A := by
        intro j hj
        simpa [W] using ih him' s (right_mem_Icc.2 hs0) j hj
      have ht' : t - s ∈ Icc 0 d := by
        refine ⟨sub_nonneg.mpr (le_of_not_ge hts), ?_⟩
        linarith [ht.2]
      have h := quadratic_tail_bound hμ hμ1 hM hd hdM hW
        (fun u hu => habs (u + s) (hmaps hu)) k hW0 (t - s) ht' n hn
      simpa [W, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  exact hind m le_rfl

private lemma displacement_of_uniform_tail {μ T B : ℝ} {Z : ℝ → L2}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (k : ℕ) (hb : ∀ t ∈ Icc 0 T, ∀ n ≥ k, |Z t n| ≤ B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    |Z t (k + 1) - Z 0 (k + 1)| ≤ 2 * B ^ 2 * t := by
  have hD (u : ℝ) (hu : u ∈ Icc 0 T) : |F μ (Z u) (k + 1)| ≤ 2 * B ^ 2 := by
    have hs : (Z u (k + 2)) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb u hu (k + 2) (by omega)) 2
    have hp : |Z u k * Z u (k + 1)| ≤ B ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hb u hu k le_rfl) (hb u hu (k + 1) (by omega)) (abs_nonneg _) hB
    simp only [F_apply, prev_succ]
    calc
      _ ≤ |μ * Z u (k + 2) ^ 2| + |Z u k * Z u (k + 1)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (μ * Z u (k + 2) ^ 2) (-(Z u k * Z u (k + 1)))
      _ ≤ 2 * B ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hμ (sq_nonneg _))]
        have h := (mul_le_of_le_one_left (sq_nonneg (Z u (k + 2))) hμ1).trans hs
        linarith
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => hasDerivWithinAt_coord (hZ u hu) (k + 1))
    (fun u hu => by simpa only [Real.norm_eq_abs] using hD u hu)
    (left_mem_Icc.2 hT) ht
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using h

/-- Uniform quadratic displacement on a compact interval, with coefficient
independent of the tail cutoff and the initial tail itself. -/
theorem tail_quadratic_displacement {μ T : ℝ} {Z : ℝ → L2}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ A : ℝ, (∀ n ≥ k, |Z 0 n| ≤ A) →
      ∀ t ∈ Icc 0 T, |Z t (k + 1) - Z 0 (k + 1)| ≤ C * A ^ 2 := by
  have hZc : ContinuousOn Z (Icc 0 T) := fun t ht => (hZ t ht).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hZc
  let M := max R 1
  have hM : 0 ≤ M := zero_le_one.trans (le_max_right _ _)
  have habs (t : ℝ) (ht : t ∈ Icc 0 T) (n : ℕ) : |Z t n| ≤ M :=
    (abs_apply_le _ _).trans ((hR t ht).trans (le_max_left _ _))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 * M * T) 0)
  have hm0 : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
  let d : ℝ := T / (m : ℝ)
  have hd : 0 ≤ d := div_nonneg hT hm0.le
  have htmd : (m : ℝ) * d = T := by dsimp [d]; field_simp
  have hdM : 4 * M * d ≤ 1 := by
    dsimp [d]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hm0).mpr (by linarith [(le_max_left _ _).trans_lt hm])
  refine ⟨2 * ((2 : ℝ) ^ m) ^ 2 * T, by positivity, ?_⟩
  intro k A hA t ht
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA k le_rfl)
  have hB0 : 0 ≤ (2 : ℝ) ^ m * A := by positivity
  have hbound := iterated_tail_bound (Z := Z) m k hμ hμ1 hM hd hdM
    (by simpa only [htmd] using hZ) (by simpa only [htmd] using habs) hA
  have hbound' : ∀ u ∈ Icc 0 T, ∀ n ≥ k, |Z u n| ≤ (2 : ℝ) ^ m * A := by
    simpa only [htmd] using hbound
  have h := displacement_of_uniform_tail hμ hμ1 hB0 hT hZ k hbound' t ht
  have hm1 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2 * ((2 : ℝ) ^ m * A) ^ 2 by positivity)
  refine h.trans (hm1.trans_eq ?_)
  ring

/-- If a strictly negative initial tail is comparable to its own neighboring
tail supremum, and its magnitude tends to zero, it stays strictly negative at
all sufficiently high shells on every fixed compact interval of existence. -/
theorem comparable_negative_tail_persists {μ T : ℝ} {Z : ℝ → L2}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    {K : ℕ} {D : ℝ} (hD : 0 < D)
    (hneg : ∀ k ≥ K, 0 < -(Z 0 (k + 1)))
    (hcomp : ∀ k ≥ K, ∀ n ≥ k, |Z 0 n| ≤ D * (-(Z 0 (k + 1))))
    (hvanish : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, -(Z 0 (k + 1)) ≤ ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T, Z t (k + 1) < 0 := by
  obtain ⟨C, hC, hbound⟩ := tail_quadratic_displacement hμ hμ1 hT hZ
  let ε := 1 / (2 * (1 + C * D ^ 2))
  have he : 0 < ε := by dsimp [ε]; positivity
  have he' : C * D ^ 2 * ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N, hN⟩ := hvanish ε he
  refine ⟨max K N, fun k hk t ht => ?_⟩
  have hk1 : K ≤ k := (le_max_left _ _).trans hk
  have hk2 : N ≤ k := (le_max_right _ _).trans hk
  let a := -(Z 0 (k + 1))
  have ha : 0 < a := hneg k hk1
  have hae : a ≤ ε := hN k hk2
  have hdis := hbound k (D * a) (hcomp k hk1) t ht
  have hdis' := (le_abs_self (Z t (k + 1) - Z 0 (k + 1))).trans hdis
  have hfac := mul_le_mul_of_nonneg_left hae (show 0 ≤ C * D ^ 2 by positivity)
  have hfac' : C * D ^ 2 * a ≤ 1 / 2 := hfac.trans he'
  have hmul := mul_le_mul_of_nonneg_right hfac' ha.le
  dsimp [a] at hdis' hmul ha
  nlinarith only [hdis', hmul, ha]


/-- In particular, any solution starting from an ordinary strictly negative
power law (possibly only after a finite prefix) stays eventually strictly
negative on each compact interval on which it exists. -/
theorem negative_power_tail_persists {μ T p c : ℝ} {Z : ℝ → L2}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hT : 0 ≤ T)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (F μ (Z t)) (Icc 0 T) t)
    (hp : 0 < p) (hc : 0 < c) {K : ℕ}
    (hinit : ∀ n ≥ K, Z 0 n = -(c / ((n : ℝ) + 1) ^ p)) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T, Z t (k + 1) < 0 := by
  apply comparable_negative_tail_persists hμ hμ1 hT hZ (K := K) (D := (2 : ℝ) ^ p)
  · positivity
  · intro k hk
    rw [hinit (k+1) (by omega), neg_neg]
    positivity
  · intro k hk n hn
    rw [hinit n (hk.trans hn), hinit (k+1) (by omega), neg_neg, abs_neg, abs_of_nonneg (by positivity)]
    have hkr : (k : ℝ) ≤ n := by exact_mod_cast hn
    have ht : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
      push_cast
      linarith
    have hR := Real.rpow_le_rpow (by positivity) ht hp.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)] at hR
    have hn' : 0 < ((n : ℝ) + 1) ^ p := by positivity
    have hk' : 0 < (((k + 1 : ℕ) : ℝ) + 1) ^ p := by positivity
    have h := mul_le_mul_of_nonneg_left hR hc.le
    calc
      _ ≤ ((2 : ℝ) ^ p * c / (((k + 1 : ℕ) : ℝ) + 1) ^ p) := by
        apply (div_le_div_iff₀ hn' hk').mpr
        nlinarith only [h]
      _ = _ := by rw [mul_div_assoc]
  · intro ε hε
    have hce : 0 < c / ε := div_pos hc hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((c / ε) ^ (1 / p))
    refine ⟨max K N, fun k hk => ?_⟩
    have hk' : K ≤ k + 1 := by have := (le_max_left K N).trans hk; omega
    rw [hinit (k + 1) hk', neg_neg, div_le_iff₀ (by positivity)]
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast (le_max_right K N).trans hk
    have hb : (c / ε) ^ (1 / p) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hb hp.le
    rw [← Real.rpow_mul hce.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
    have h := (div_le_iff₀ hε).mp hpow
    nlinarith only [h]

end Obukhov
