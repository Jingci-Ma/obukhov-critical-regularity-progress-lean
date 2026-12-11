import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# No self-similar blow-up with a vanishing critical tail

Rescaled Obukhov lattice on `ℤ`: `Z_k' = μ Z_{k+1}^2 - Z_{k-1} Z_k`.
Self-similar ansatz `Z_k(t) = g(b^k (T - t)) / (T - t)` with any `b > 1`.
With `f y = g y / y` the ansatz is equivalent (at `k = 0`) to the pantograph equation
`f'(y) = b⁻¹ f(y/b) f(y) - μ b² f(b y)²` on `y > 0`.

Main results:
* `liouville`: if `0 ≤ μ ≤ 1` and `y f(y) → 0` as `y → ∞`, then `f = 0` on `(0, ∞)`.
* `no_selfSimilar`: a self-similar lattice solution whose high modes tend to zero uniformly
  over one self-similar period vanishes identically for `t < T`.
* `besov_selfSimilar`: the constant profile `g ≡ -1/(1-μ)` is an exact self-similar solution,
  so the tail hypothesis cannot be dropped.
-/

open Set

namespace Obukhov.SelfSimilar

/-- If `|f'(z)| ≤ C/z²` on `[y, ∞)` and `f` gets arbitrarily small there, then `|f y| ≤ C/y`. -/
theorem tail_bound {f f' : ℝ → ℝ} {y C : ℝ} (hy : 0 < y)
    (hd : ∀ z, y ≤ z → HasDerivAt f (f' z) z)
    (hb : ∀ z, y ≤ z → |f' z| ≤ C / z ^ 2)
    (hlim : ∀ η > 0, ∃ Z ≥ y, |f Z| ≤ η) : |f y| ≤ C / y := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hb y le_rfl)
    have hy2 : 0 < y ^ 2 := by positivity
    by_contra h
    push_neg at h
    have : C / y ^ 2 < 0 := div_neg_of_neg_of_pos h hy2
    linarith
  have key : ∀ Z, y ≤ Z → |f y| ≤ C / y + |f Z| := by
    intro Z hZ
    have hder : ∀ s : ℝ, ∀ z ∈ interior (Icc y Z),
        HasDerivWithinAt (fun z => f z + s * (C / z)) (f' z + s * (-(C / z ^ 2)))
          (interior (Icc y Z)) z := by
      intro s z hz
      rw [interior_Icc] at hz
      have hz0 : 0 < z := hy.trans hz.1
      have h2 : HasDerivAt (fun z : ℝ => C / z) (-(C / z ^ 2)) z := by
        have := (hasDerivAt_inv hz0.ne').const_mul C
        convert this using 1
        rw [mul_neg, div_eq_mul_inv]
      exact ((hd z hz.1.le).add (h2.const_mul s)).hasDerivWithinAt
    have hcont : ∀ s : ℝ, ContinuousOn (fun z => f z + s * (C / z)) (Icc y Z) := by
      intro s z hz
      have hz0 : 0 < z := hy.trans_le hz.1
      exact ((hd z hz.1).continuousAt.add (continuousAt_const.mul
        (continuousAt_const.div continuousAt_id hz0.ne'))).continuousWithinAt
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y Z) (hcont (-1))
      (hder (-1)) (by
        intro z hz
        rw [interior_Icc] at hz
        have h1 := hb z hz.1.le
        have h2 := neg_abs_le (f' z)
        linarith)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y Z) (hcont 1)
      (hder 1) (by
        intro z hz
        rw [interior_Icc] at hz
        have h1 := hb z hz.1.le
        have h2 := le_abs_self (f' z)
        linarith)
    have hyI : y ∈ Icc y Z := ⟨le_rfl, hZ⟩
    have hZI : Z ∈ Icc y Z := ⟨hZ, le_rfl⟩
    have e1 := hmono hyI hZI hZ
    have e2 := hanti hyI hZI hZ
    have hCZ : 0 ≤ C / Z := div_nonneg hC (hy.le.trans hZ)
    simp only at e1 e2
    have a1 := neg_abs_le (f Z)
    have a2 := le_abs_self (f Z)
    rw [abs_le]
    constructor <;> linarith
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  obtain ⟨Z, hZ, hfZ⟩ := hlim η hη
  linarith [key Z hZ]

/-- Backward propagation: if `f = 0` on `[Y, ∞)` then `f = 0` on `[Y/b, ∞)`. -/
theorem back_step {b μ : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hf : ∀ y > 0, HasDerivAt f (b⁻¹ * f (y / b) * f y - μ * b ^ 2 * f (b * y) ^ 2) y)
    {Y : ℝ} (hY : 0 < Y) (h0 : ∀ y ≥ Y, f y = 0) : ∀ y ≥ Y / b, f y = 0 := by
  have hb0 : 0 < b := by linarith
  have hYb : 0 < Y / b := div_pos hY hb0
  have hcf : ∀ y > 0, ContinuousAt f y := fun y hy => (hf y hy).continuousAt
  set a : ℝ → ℝ := fun t => b⁻¹ * f (t / b) with ha_def
  have ha : ContinuousOn a (Icc (Y / b) Y) := by
    intro t ht
    have ht0 : 0 < t / b := div_pos (hYb.trans_le ht.1) hb0
    have hc : ContinuousAt (fun x : ℝ => f (x / b)) t :=
      ContinuousAt.comp (g := f) (f := fun x : ℝ => x / b) (hcf _ ht0)
        ((continuous_id.div_const b).continuousAt)
    exact (continuousAt_const.mul hc).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hEq : EqOn f (fun _ => (0 : ℝ)) (Icc (Y / b) Y) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun t x => a t * x)
      (s := fun _ => univ) (K := Real.toNNReal K) ?_ ?_ ?_ (fun _ _ => mem_univ _)
      continuousOn_const ?_ (fun _ _ => mem_univ _) (h0 Y le_rfl)
    · intro t ht
      refine LipschitzWith.lipschitzOnWith ?_
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      have h1 := hK t (Ioc_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at h1
      exact mul_le_mul_of_nonneg_right (h1.trans (Real.le_coe_toNNReal K)) (abs_nonneg _)
    · intro t ht
      exact (hcf t (hYb.trans_le ht.1)).continuousWithinAt
    · intro t ht
      have ht0 : 0 < t := hYb.trans ht.1
      have hbt : f (b * t) = 0 := h0 _ (by
        have h1 := ht.1
        rw [div_lt_iff₀ hb0] at h1
        linarith)
      have h2 := (hf t ht0).hasDerivWithinAt (s := Iic t)
      rw [hbt] at h2
      convert h2 using 1
      simp only [ha_def]
      ring
    · intro t _
      convert hasDerivWithinAt_const t (Iic t) (0 : ℝ) using 1
      simp
  intro y hy
  rcases le_or_gt Y y with h | h
  · exact h0 y h
  · exact hEq ⟨hy, h.le⟩

/-- **Liouville theorem.** A solution of the self-similar pantograph equation with vanishing
critical tail `y f(y) → 0` vanishes on `(0, ∞)`. -/
theorem liouville {b μ : ℝ} (hb : 1 < b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ y > 0, HasDerivAt f (b⁻¹ * f (y / b) * f y - μ * b ^ 2 * f (b * y) ^ 2) y)
    (htail : ∀ ε > 0, ∃ Y, ∀ y ≥ Y, |y * f y| ≤ ε) : ∀ y > 0, f y = 0 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨Y1, hY1⟩ := htail (1 / 4) (by norm_num)
  set Y0 := max Y1 1 with hY0_def
  have hY0 : 0 < Y0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Y := b * Y0 with hY_def
  have hY : 0 < Y := mul_pos hb0 hY0
  have hYY0 : Y0 ≤ Y := by rw [hY_def]; nlinarith
  have boot : ∀ n : ℕ, ∀ y ≥ Y, |y * f y| ≤ (1 / 4) * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa using hY1 y (le_trans (le_max_left _ _) (hYY0.trans hy))
    | succ n ih =>
      intro y hy
      set ε : ℝ := (1 / 4) * (1 / 2) ^ n with hε_def
      have hε : ε ≤ 1 / 4 := by
        have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [hε_def]; nlinarith
      have hε0 : 0 ≤ ε := by positivity
      have hy0 : 0 < y := hY.trans_le hy
      have hbound : ∀ z, y ≤ z →
          |b⁻¹ * f (z / b) * f z - μ * b ^ 2 * f (b * z) ^ 2| ≤ ε / 2 / z ^ 2 := by
        intro z hz
        have hz0 : 0 < z := hy0.trans_le hz
        have hzY : Y ≤ z := hy.trans hz
        have g1 : |z * f z| ≤ ε := ih z hzY
        have g2 : |(b * z) * f (b * z)| ≤ ε := ih (b * z) (by nlinarith)
        have g3 : |(z / b) * f (z / b)| ≤ 1 / 4 := hY1 (z / b) (by
          have : Y0 ≤ z / b := by
            rw [le_div_iff₀ hb0]; linarith [mul_comm b Y0]
          exact le_trans (le_max_left _ _) this)
        have key : z ^ 2 * (b⁻¹ * f (z / b) * f z - μ * b ^ 2 * f (b * z) ^ 2)
            = ((z / b) * f (z / b)) * (z * f z) - μ * ((b * z) * f (b * z)) ^ 2 := by
          field_simp
        have hAB : |((z / b) * f (z / b)) * (z * f z)| ≤ (1 / 4) * ε := by
          rw [abs_mul]; exact mul_le_mul g3 g1 (abs_nonneg _) (by norm_num)
        have hC2 : μ * ((b * z) * f (b * z)) ^ 2 ≤ 1 * (ε * ε) := by
          have : ((b * z) * f (b * z)) ^ 2 ≤ ε * ε := by
            rw [← sq_abs, sq]; exact mul_le_mul g2 g2 (abs_nonneg _) hε0
          exact mul_le_mul hμ1 this (sq_nonneg _) (by norm_num)
        have hC0 : 0 ≤ μ * ((b * z) * f (b * z)) ^ 2 := mul_nonneg hμ0 (sq_nonneg _)
        have hεε : ε * ε ≤ ε / 4 := by nlinarith
        have hAB' := abs_le.mp hAB
        have hfin : |z ^ 2 * (b⁻¹ * f (z / b) * f z - μ * b ^ 2 * f (b * z) ^ 2)| ≤ ε / 2 := by
          rw [key, abs_le]; constructor <;> linarith [hAB'.1, hAB'.2]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < z ^ 2)] at hfin
        rw [le_div_iff₀ (by positivity)]
        linarith [mul_comm (z ^ 2) |b⁻¹ * f (z / b) * f z - μ * b ^ 2 * f (b * z) ^ 2|]
      have hlim : ∀ η > 0, ∃ Z ≥ y, |f Z| ≤ η := by
        intro η hη
        refine ⟨max y (1 / (4 * η)), le_max_left _ _, ?_⟩
        set Z := max y (1 / (4 * η))
        have hZ0 : 0 < Z := hy0.trans_le (le_max_left _ _)
        have h1 : |Z * f Z| ≤ 1 / 4 := (ih Z (hy.trans (le_max_left _ _))).trans hε
        rw [abs_mul, abs_of_pos hZ0] at h1
        have h4 : 1 / (4 * η) ≤ Z := le_max_right _ _
        have h5 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * η)).mp h4
        by_contra hc
        push_neg at hc
        have := mul_lt_mul_of_pos_left hc hZ0
        linarith
      have htb := tail_bound (f := f)
        (f' := fun z => b⁻¹ * f (z / b) * f z - μ * b ^ 2 * f (b * z) ^ 2) (C := ε / 2) hy0
        (fun z hz => hf z (hy0.trans_le hz)) hbound hlim
      rw [abs_mul, abs_of_pos hy0]
      calc y * |f y| ≤ y * (ε / 2 / y) := mul_le_mul_of_nonneg_left htb hy0.le
        _ = (1 / 4) * (1 / 2) ^ (n + 1) := by rw [hε_def]; field_simp; ring
  have hfar : ∀ y ≥ Y, f y = 0 := by
    intro y hy
    have hy0 : 0 < y := hY.trans_le hy
    have habs : |y * f y| = 0 := by
      by_contra hne
      have hpos : 0 < 4 * |y * f y| := by positivity
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      have := boot n y hy
      linarith
    have : y * f y = 0 := abs_eq_zero.mp habs
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy0.ne'
    · exact h
  have hback : ∀ n : ℕ, ∀ y ≥ Y / b ^ n, f y = 0 := by
    intro n
    induction n with
    | zero => simpa using hfar
    | succ n ih =>
      have hpos : 0 < Y / b ^ n := div_pos hY (pow_pos hb0 n)
      have := back_step hb hf hpos ih
      intro y hy
      apply this
      rwa [pow_succ, ← div_div] at hy
  intro y hy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hy hY) (inv_lt_one_of_one_lt₀ hb)
  apply hback n y
  have hbn : 0 < b ^ n := pow_pos hb0 n
  rw [inv_pow, lt_div_iff₀ hY] at hn
  have h2 := (inv_mul_lt_iff₀ hbn).mp hn
  rw [ge_iff_le, div_le_iff₀ hbn]
  linarith [mul_comm (b ^ n) y]

/-- **No self-similar blow-up with vanishing critical tail.** A self-similar solution
`Z_k(t) = g(b^k (T-t)) / (T-t)` of `Z_k' = μ Z_{k+1}² - Z_{k-1} Z_k` on `ℤ`, whose modes
`k ≥ K` tend to zero uniformly over one self-similar period `[t0, T - (T-t0)/b]`, vanishes
identically before `T`. -/
theorem no_selfSimilar {b μ T : ℝ} (hb : 1 < b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (Z : ℤ → ℝ → ℝ) (g : ℝ → ℝ)
    (hZ : ∀ k : ℤ, ∀ t < T, Z k t = g (b ^ k * (T - t)) / (T - t))
    (hode : ∀ k : ℤ, ∀ t < T,
      HasDerivAt (Z k) (μ * Z (k + 1) t ^ 2 - Z (k - 1) t * Z k t) t)
    {t0 : ℝ} (ht0 : t0 < T)
    (htail : ∀ ε > 0, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ t ∈ Icc t0 (T - (T - t0) / b), |Z k t| ≤ ε) :
    ∀ k : ℤ, ∀ t < T, Z k t = 0 := by
  have hb0 : 0 < b := by linarith
  set f : ℝ → ℝ := fun y => Z 0 (T - y) with hf_def
  have hfg : ∀ y > 0, y * f y = g y := by
    intro y hy
    simp only [hf_def]
    rw [hZ 0 (T - y) (by linarith)]
    simp only [zpow_zero, one_mul, sub_sub_cancel]
    field_simp
  have hf : ∀ y > 0, HasDerivAt f (b⁻¹ * f (y / b) * f y - μ * b ^ 2 * f (b * y) ^ 2) y := by
    intro y hy
    have h := hode 0 (T - y) (by linarith)
    simp only [zero_add, zero_sub] at h
    have hc := HasDerivAt.comp_const_sub T y h
    have e1 : Z 1 (T - y) = b * f (b * y) := by
      simp only [hf_def]
      rw [hZ 1 (T - y) (by linarith), hZ 0 (T - b * y) (by nlinarith)]
      simp only [zpow_one, zpow_zero, one_mul, sub_sub_cancel]
      field_simp
    have e2 : Z (-1) (T - y) = b⁻¹ * f (y / b) := by
      simp only [hf_def]
      rw [hZ (-1) (T - y) (by linarith), hZ 0 (T - y / b) (by
        have : 0 < y / b := div_pos hy hb0
        linarith)]
      simp only [zpow_neg, zpow_one, zpow_zero, one_mul, sub_sub_cancel, inv_mul_eq_div]
      field_simp
    convert hc using 1
    rw [e1, e2]
    ring
  have htail' : ∀ ε > 0, ∃ Y, ∀ y ≥ Y, |y * f y| ≤ ε := by
    intro ε hε
    set s0 := T - t0 with hs0_def
    have hs0 : 0 < s0 := by linarith
    set s1 := s0 / b with hs1_def
    have hs1 : 0 < s1 := div_pos hs0 hb0
    obtain ⟨K, hK⟩ := htail (ε / s0) (div_pos hε hs0)
    refine ⟨s1 * b ^ K, fun y hy => ?_⟩
    have hbK : 0 < b ^ K := pow_pos hb0 K
    have hy0 : 0 < y := (mul_pos hs1 hbK).trans_le hy
    have hx : b ^ K ≤ y / s1 := by rw [le_div_iff₀ hs1]; linarith [mul_comm s1 (b ^ K)]
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (one_le_pow₀ hb.le |>.trans hx) hb
    have hKk : K ≤ k := by
      have := (pow_lt_pow_iff_right₀ hb).mp (hx.trans_lt hk2)
      omega
    have hbk : 0 < b ^ k := pow_pos hb0 k
    set s := y / b ^ k with hs_def
    have hs_lo : s1 ≤ s := by
      rw [hs_def, le_div_iff₀ hbk]
      rw [le_div_iff₀ hs1] at hk1
      linarith [mul_comm s1 (b ^ k)]
    have hs_hi : s < s0 := by
      rw [hs_def, div_lt_iff₀ hbk]
      rw [div_lt_iff₀ hs1, pow_succ] at hk2
      have : s1 * b = s0 := by rw [hs1_def]; field_simp
      nlinarith
    have hs0' : 0 < s := hs1.trans_le hs_lo
    have hmem : T - s ∈ Icc t0 (T - (T - t0) / b) := by
      constructor
      · linarith
      · have : (T - t0) / b = s1 := rfl
        linarith
    have hZk := hK k hKk (T - s) hmem
    have hval : Z (k : ℤ) (T - s) = g y / s := by
      rw [hZ k (T - s) (by linarith), sub_sub_cancel, zpow_natCast, hs_def]
      congr 2
      field_simp
    rw [hval, abs_div, abs_of_pos hs0', div_le_iff₀ hs0'] at hZk
    rw [hfg y hy0]
    calc |g y| ≤ ε / s0 * s := hZk
      _ ≤ ε / s0 * s0 := by gcongr
      _ = ε := by field_simp
  have hzero := liouville hb hμ0 hμ1 hf htail'
  intro k t ht
  have hs : 0 < T - t := by linarith
  have hw : 0 < b ^ k * (T - t) := mul_pos (zpow_pos hb0 k) hs
  rw [hZ k t ht, ← hfg _ hw, hzero _ hw, mul_zero, zero_div]

/-- The Besov-type profile `Z_k(t) = -1 / ((1 - μ)(T - t))` is an exact self-similar solution
(for every `b`), so the vanishing-tail hypothesis in `no_selfSimilar` cannot be dropped. -/
theorem besov_selfSimilar {μ T : ℝ} (hμ1 : μ < 1) (t : ℝ) (ht : t < T) :
    HasDerivAt (fun t => -1 / ((1 - μ) * (T - t)))
      (μ * (-1 / ((1 - μ) * (T - t))) ^ 2
        - (-1 / ((1 - μ) * (T - t))) * (-1 / ((1 - μ) * (T - t)))) t := by
  have hs : T - t ≠ 0 := by linarith
  have hm : 1 - μ ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => (1 - μ) * (T - t)) (-(1 - μ)) t := by
    have := ((hasDerivAt_id t).const_sub T).const_mul (1 - μ)
    simpa using this
  have h2 := h1.inv (mul_ne_zero hm hs)
  have h3 := h2.const_mul (-1)
  convert h3 using 1
  field_simp
  ring

end Obukhov.SelfSimilar
