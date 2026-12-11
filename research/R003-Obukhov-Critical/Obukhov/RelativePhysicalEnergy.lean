import Obukhov.Valley

/-! Relative geometric energy for two critical solutions. The pure cubic
term of the difference cancels, so only one reference amplitude bound is needed. -/

open Set
open scoped InnerProductSpace

noncomputable section

namespace Obukhov

def physicalWeight (μ : ℝ) (k : ℕ) : ℝ := μ^k

theorem abs_physicalWeight_le_one {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (k : ℕ) :
    |physicalWeight μ k| ≤ 1 := by
  unfold physicalWeight
  rw [abs_of_nonneg (pow_nonneg hμ _)]
  exact pow_le_one₀ hμ hμ1

/-- The squared geometric physical norm. -/
def physicalSq (μ : ℝ) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (w : L2) : ℝ :=
  ⟪wmul (physicalWeight μ) (abs_physicalWeight_le_one hμ hμ1) w, w⟫_ℝ

theorem physicalSq_eq_tsum {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (w : L2) :
    physicalSq μ hμ hμ1 w = ∑' k : ℕ, μ^k*(w k)^2 := by
  rw [physicalSq, inner_wmul]
  simp only [physicalWeight, pow_two, mul_assoc]

private lemma relative_prefix_sum {f : ℕ → ℝ} (hf : Summable f) :
    Summable (prev f) ∧ (∑' k, prev f k) = ∑' k, f k := by
  have hp : Summable (prev f) := by
    rw [← summable_nat_add_iff 1]
    simpa using hf
  refine ⟨hp,?_⟩
  rw [hp.tsum_eq_zero_add]
  simp

/-- Scalar form of the one-sided-coefficient relative-energy bound. It is
an absolute bound, so it works backwards in time as well. -/
theorem relative_inner_bound {μ M : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hM : 0 ≤ M) (y w : L2) (hy : ∀ k, |y k| ≤ M) :
    |⟪wmul (physicalWeight μ) (abs_physicalWeight_le_one hμ hμ1) w,
      F μ (y+w) - F μ y⟫_ℝ| ≤ 3*M*physicalSq μ hμ hμ1 w := by
  let Q := physicalWeight μ
  let hQ := abs_physicalWeight_le_one hμ hμ1
  let a (k : ℕ) := μ^k*(w k)^2
  let c (k : ℕ) := μ^(k+1)*w k*y (k+1)*w (k+1)
  let d (k : ℕ) := μ^(k+1)*y k*(w (k+1))^2
  have ha : Summable a := by
    simpa only [a,Q,physicalWeight,pow_two,mul_assoc] using summable_wsq Q hQ w w
  have ha' : Summable (fun k : ℕ => a (k+1)) := (summable_nat_add_iff (f := a) 1).2 ha
  have ha0 : ∀ k, 0 ≤ a k := fun _ => mul_nonneg (pow_nonneg hμ _) (sq_nonneg _)
  have hshift : (∑' k, a (k+1)) ≤ ∑' k, a k := by
    have he := ha.tsum_eq_zero_add
    linarith only [he,ha0 0]
  have hcpt (k : ℕ) : ‖c k‖ ≤ M*(a k+a (k+1)) := by
    have hmul : |w k| * |w (k+1)| ≤ (w k)^2+(w (k+1))^2 := by
      nlinarith [sq_abs (w k), sq_abs (w (k+1)), sq_nonneg (|w k|-|w (k+1)|)]
    have hw : μ^(k+1) ≤ μ^k := pow_le_pow_of_le_one hμ hμ1 (Nat.le_succ _)
    have hcW : μ^(k+1)*(|w k| * |w (k+1)|) ≤ a k+a (k+1) := by
      dsimp only [a]
      have h1 := mul_le_mul_of_nonneg_left hmul (pow_nonneg hμ (k+1))
      have h2 := mul_le_mul_of_nonneg_right hw (sq_nonneg (w k))
      nlinarith only [h1,h2]
    dsimp only [c]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hμ _)]
    calc
      _ = |y (k+1)| * (μ^(k+1)*(|w k| * |w (k+1)|)) := by ring
      _ ≤ M*(μ^(k+1)*(|w k| * |w (k+1)|)) :=
        mul_le_mul_of_nonneg_right (hy _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hcW hM
  have hdpt (k : ℕ) : ‖d k‖ ≤ M*a (k+1) := by
    dsimp only [d,a]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hμ _),
      abs_of_nonneg (sq_nonneg (w (k+1)))]
    calc
      _ = |y k| * (μ^(k+1)*(w (k+1))^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hy _) (by positivity)
  have hcn : Summable (fun k => ‖c k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcpt ((ha.add ha').mul_left M)
  have hdn : Summable (fun k => ‖d k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdpt (ha'.mul_left M)
  have hc : Summable c := hcn.of_norm
  have hd : Summable d := hdn.of_norm
  have hC : |∑' k,c k| ≤ 2*M*(∑' k,a k) := by
    have h := (norm_tsum_le_tsum_norm hcn).trans
      (hcn.tsum_le_tsum hcpt ((ha.add ha').mul_left M))
    rw [Real.norm_eq_abs, tsum_mul_left, ha.tsum_add ha'] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hshift hM]
  have hD : |∑' k,d k| ≤ M*(∑' k,a k) := by
    have h := (norm_tsum_le_tsum_norm hdn).trans (hdn.tsum_le_tsum hdpt (ha'.mul_left M))
    rw [Real.norm_eq_abs, tsum_mul_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hshift hM)
  let f := F μ (y+w)-F μ y-F μ w
  have hidentity (k : ℕ) : Q k*w k*f k = 2*c k-prev c k-prev d k := by
    cases k with
    | zero =>
      simp only [Q,physicalWeight,f,lp.coeFn_sub,Pi.sub_apply,F_apply,lp.coeFn_add,Pi.add_apply,
        prev_zero,c,pow_zero,Nat.zero_add,pow_one]
      ring
    | succ j =>
      simp only [Q,physicalWeight,f,lp.coeFn_sub,Pi.sub_apply,F_apply,lp.coeFn_add,Pi.add_apply,
        prev_succ,c,d]
      rw [pow_succ μ (j+1)]
      ring
  have hf : ⟪wmul Q hQ w, f⟫_ℝ = (∑' k,c k) - ∑' k,d k := by
    rw [inner_wmul]
    simp only [hidentity]
    rw [((hc.mul_left 2).sub (relative_prefix_sum hc).1).tsum_sub (relative_prefix_sum hd).1,
      (hc.mul_left 2).tsum_sub (relative_prefix_sum hc).1, tsum_mul_left,
      (relative_prefix_sum hc).2, (relative_prefix_sum hd).2]
    ring
  have hw : ⟪wmul Q hQ w, F μ w⟫_ℝ = 0 := by
    rw [inner_wmul_F]
    simp [Q,physicalWeight,pow_succ']
  have hfinal : ⟪wmul Q hQ w, F μ (y+w)-F μ y⟫_ℝ = (∑' k,c k) - ∑' k,d k := by
    rw [show F μ (y+w)-F μ y = f+F μ w by dsimp [f]; abel, inner_add_right, hf, hw, add_zero]
  rw [physicalSq_eq_tsum]
  change |⟪wmul Q hQ w, F μ (y+w)-F μ y⟫_ℝ| ≤ 3*M*(∑' k,a k)
  rw [hfinal]
  exact (abs_sub _ _).trans (by linarith only [hC,hD])

/-- Along two proper solutions, relative physical energy has an absolute
logarithmic derivative bound depending only on the reference solution. -/
theorem relative_physical_deriv {μ M t : ℝ} {S : Set ℝ}
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hM : 0 ≤ M)
    {X Y : ℝ → L2}
    (hX : HasDerivWithinAt X (F μ (X t)) S t)
    (hY : HasDerivWithinAt Y (F μ (Y t)) S t)
    (hbound : ∀ k, |Y t k| ≤ M) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun s => physicalSq μ hμ hμ1 (X s-Y s)) d S t ∧
      |d| ≤ 6*M*physicalSq μ hμ hμ1 (X t-Y t) := by
  let D := wmul (physicalWeight μ) (abs_physicalWeight_le_one hμ hμ1)
  have hw := hX.sub hY
  have hD : HasDerivWithinAt (fun s => D (X s-Y s)) (D (F μ (X t)-F μ (Y t))) S t :=
    D.hasFDerivAt.comp_hasDerivWithinAt t hw
  have h := hD.inner ℝ hw
  let v := ⟪D (X t-Y t), F μ (X t)-F μ (Y t)⟫_ℝ
  have he : ⟪D (F μ (X t)-F μ (Y t)), X t-Y t⟫_ℝ = v := by
    exact inner_wmul_symm _ _ _ _
  change HasDerivWithinAt (fun s => physicalSq μ hμ hμ1 (X s-Y s))
    (v + ⟪D (F μ (X t) - F μ (Y t)), X t - Y t⟫_ℝ) S t at h
  rw [he] at h
  refine ⟨v+v,h,?_⟩
  have hv := relative_inner_bound hμ hμ1 hM (Y t) (X t-Y t) hbound
  rw [show Y t+(X t-Y t) = X t by abel] at hv
  change |v| ≤ _ at hv
  rw [show v+v = 2*v by ring, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  nlinarith only [hv]

theorem physicalSq_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (w : L2) :
    0 ≤ physicalSq μ hμ hμ1 w := by
  rw [physicalSq_eq_tsum]
  exact tsum_nonneg fun k => mul_nonneg (pow_nonneg hμ k) (sq_nonneg _)

theorem eq_zero_of_physicalSq_eq_zero {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {w : L2} (h : physicalSq μ hμ.le hμ1 w = 0) : w = 0 := by
  ext k
  have hs : Summable (fun j : ℕ => μ^j*(w j)^2) := by
    simpa only [physicalWeight,pow_two,mul_assoc] using
      summable_wsq (physicalWeight μ) (abs_physicalWeight_le_one hμ.le hμ1) w w
  have hk := hs.le_tsum k (fun j _ => mul_nonneg (pow_nonneg hμ.le j) (sq_nonneg (w j)))
  rw [← physicalSq_eq_tsum hμ.le hμ1, h] at hk
  have hz := nonpos_of_mul_nonpos_right hk (pow_pos hμ k)
  have hw : w k = 0 := by nlinarith only [hz,sq_nonneg (w k)]
  simpa using hw

theorem physicalSq_add_le {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (x y : L2) :
    physicalSq μ hμ hμ1 (x+y) ≤
      2*(physicalSq μ hμ hμ1 x+physicalSq μ hμ hμ1 y) := by
  let b (w : L2) (k : ℕ) := μ^k*(w k)^2
  have hs (w : L2) : Summable (b w) := by
    simpa only [b,physicalWeight,pow_two,mul_assoc] using
      summable_wsq (physicalWeight μ) (abs_physicalWeight_le_one hμ hμ1) w w
  have hi (k : ℕ) : b (x+y) k ≤ 2*(b x k+b y k) := by
    dsimp only [b]
    rw [lp.coeFn_add, Pi.add_apply]
    have he : (x k+y k)^2 ≤ 2*((x k)^2+(y k)^2) := by
      nlinarith only [sq_nonneg (x k-y k)]
    nlinarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hμ k)]
  have h := (hs (x+y)).tsum_le_tsum hi (((hs x).add (hs y)).mul_left 2)
  rw [tsum_mul_left, (hs x).tsum_add (hs y)] at h
  rw [physicalSq_eq_tsum,physicalSq_eq_tsum,physicalSq_eq_tsum]
  exact h

theorem physicalSq_neg {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (x : L2) :
    physicalSq μ hμ hμ1 (-x) = physicalSq μ hμ hμ1 x := by
  rw [physicalSq_eq_tsum,physicalSq_eq_tsum]
  simp

theorem physicalSq_le_critical_sq {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (x : L2) :
    physicalSq μ hμ hμ1 x ≤ ‖x‖^2 :=
  inner_wmul_self_le _ _ _

end Obukhov
