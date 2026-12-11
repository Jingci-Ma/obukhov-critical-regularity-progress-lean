import Obukhov.ExactMaximumEntropyBurst

open Set MeasureTheory
open scoped Interval
namespace Obukhov

private theorem older_seed_global_coeff {a l v u m B : ℝ} {x d f : ℝ → ℝ}
    (hal : a ≤ l) (hlv : l < v) (hvu : v ≤ u)
    (hm : 0 < m) (hxu : 0 ≤ x u)
    (hx : ContinuousOn x (Icc a u)) (hd : Continuous d)
    (hf : ContinuousOn f (Icc a u)) (hf0 : ∀ t ∈ Icc a u, 0 ≤ f t)
    (hxd : ∀ t ∈ Ioo a u, HasDerivAt x (d t*x t-f t) t)
    (hforce : ∀ t ∈ Icc l v, m ≤ f t)
    (hbudget : ∀ t ∈ Icc l v, (∫ z in l..t, d z) ≤ B) :
    m*(v-l)*Real.exp (-(∫ z in a..l, d z)-B) ≤ x a ∧
      0 < x a ∧
      Real.log (m*(v-l)/x a)-B ≤ ∫ z in a..l, d z := by
  have hau : a ≤ u := hal.trans (hlv.le.trans hvu)
  let A := fun t => ∫ z in l..t, d z
  let J := fun t => Real.exp (-A t)
  have hA (t : ℝ) : HasDerivAt A (d t) t := (hd.integral_hasStrictDerivAt l t).hasDerivAt
  have hJ (t : ℝ) : HasDerivAt J (J t*(-d t)) t := (hA t).neg.exp
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun t => (hJ t).continuousAt
  have hA0 : -A a = ∫ z in a..l, d z := by
    dsimp [A]
    rw [intervalIntegral.integral_symm a l, neg_neg]
  have hder (t : ℝ) (ht : t ∈ Ioo a u) :
      HasDerivAt (fun t => J t*x t) (-(J t*f t)) t := by
    convert (hJ t).mul (hxd t ht) using 1
    ring
  have hInt := hJc.continuousOn.mul hf
  have hI : IntervalIntegrable (fun t => J t*f t) volume a u := hInt.intervalIntegrable_of_Icc hau
  have hbal := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hau
    (hJc.continuousOn.mul hx) hder hI.neg
  rw [intervalIntegral.integral_neg] at hbal
  have hrestrict := intervalIntegral.integral_mono_interval hal hlv.le hvu
    (ae_restrict_mem measurableSet_Ioc |>.mono (fun t ht =>
      mul_nonneg (Real.exp_pos _).le (hf0 t ⟨ht.1.le,ht.2⟩))) hI
  have hlow := intervalIntegral.integral_mono_on (μ := volume) hlv.le
    (continuous_const.intervalIntegrable l v : IntervalIntegrable (fun _ => m*Real.exp (-B)) volume l v)
    ((hInt.mono (Icc_subset_Icc hal hvu)).intervalIntegrable_of_Icc hlv.le) (fun t ht => by
      have hh : Real.exp (-B) ≤ J t := Real.exp_le_exp.2 (neg_le_neg (hbudget t ht))
      calc
        _ ≤ m*J t := mul_le_mul_of_nonneg_left hh hm.le
        _ ≤ J t*f t := by rw [mul_comm m]; exact mul_le_mul_of_nonneg_left (hforce t ht) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hweighted : m*(v-l)*Real.exp (-B) ≤ J a*x a := by
    linarith only [hlow,hrestrict,hbal,mul_nonneg (Real.exp_pos (-A u)).le hxu]
  have hlower : m*(v-l)*Real.exp (-(∫ z in a..l, d z)-B) ≤ x a := by
    have hh := mul_le_mul_of_nonneg_left hweighted (Real.exp_pos (A a)).le
    have hleft : Real.exp (A a)*(m*(v-l)*Real.exp (-B)) =
        m*(v-l)*Real.exp (-(∫ z in a..l, d z)-B) := by
      have ha' : A a = -(∫ z in a..l, d z) := by linarith only [hA0]
      calc
        _ = m*(v-l)*(Real.exp (A a)*Real.exp (-B)) := by ring
        _ = _ := by rw [← Real.exp_add,ha']; rfl
    have hright : Real.exp (A a)*(J a*x a) = x a := by
      dsimp [J]
      rw [←mul_assoc,←Real.exp_add, add_neg_cancel,Real.exp_zero,one_mul]
    rwa [hleft,hright] at hh
  have hxa : 0 < x a := (mul_pos (mul_pos hm (sub_pos.mpr hlv)) (Real.exp_pos _)).trans_le hlower
  have hlog : Real.log (m*(v-l)/x a) ≤ (∫ z in a..l, d z)+B := by
    apply (Real.log_le_iff_le_exp (div_pos (mul_pos hm (sub_pos.mpr hlv)) hxa)).2
    apply (div_le_iff₀ hxa).2
    have hh := mul_le_mul_of_nonneg_right hlower (Real.exp_pos ((∫ z in a..l, d z)+B)).le
    have hprod : (Real.exp (-(∫ z in a..l, d z)-B))*(Real.exp ((∫ z in a..l, d z)+B)) = 1 := by
      rw [←Real.exp_add, show -(∫ z in a..l, d z)-B+((∫ z in a..l, d z)+B)=0 by ring,
        Real.exp_zero]
    rw [mul_assoc,hprod,mul_one,mul_comm (x a)] at hh
    exact hh
  exact ⟨hlower, hxa, by linarith only [hlog]⟩

/-- Signed loading is necessary before a window of uniformly positive forcing
if a coordinate remains nonnegative at the later endpoint. -/
theorem signed_older_seed {a l v u m B : ℝ} {x d f : ℝ → ℝ}
    (hal : a ≤ l) (hlv : l < v) (hvu : v ≤ u)
    (hm : 0 < m) (hxu : 0 ≤ x u)
    (hx : ContinuousOn x (Icc a u)) (hd : ContinuousOn d (Icc a u))
    (hf : ContinuousOn f (Icc a u)) (hf0 : ∀ t ∈ Icc a u, 0 ≤ f t)
    (hxd : ∀ t ∈ Ioo a u, HasDerivAt x (d t*x t-f t) t)
    (hforce : ∀ t ∈ Icc l v, m ≤ f t)
    (hbudget : ∀ t ∈ Icc l v, (∫ z in l..t, d z) ≤ B) :
    m*(v-l)*Real.exp (-(∫ z in a..l, d z)-B) ≤ x a ∧
      0 < x a ∧
      Real.log (m*(v-l)/x a)-B ≤ ∫ z in a..l, d z := by
  have hau : a ≤ u := hal.trans (hlv.le.trans hvu)
  let q := fun t : ℝ => min u (max a t)
  have hq : Continuous q := continuous_const.min (continuous_const.max continuous_id)
  have hqm : MapsTo q univ (Icc a u) := fun t _ =>
    ⟨le_min hau (le_max_left _ _), min_le_left _ _⟩
  let e := d ∘ q
  have hec : Continuous e := continuousOn_univ.1 (hd.comp hq.continuousOn hqm)
  have he_eq (t : ℝ) (ht : t ∈ Icc a u) : e t = d t := by
    simp [e, q, max_eq_right ht.1, min_eq_right ht.2]
  have heInt (p t : ℝ) (hpa : a ≤ p) (hpt : p ≤ t) (htu : t ≤ u) :
      (∫ z in p..t, e z) = ∫ z in p..t, d z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hpt]
    intro z hz
    exact he_eq z ⟨hpa.trans hz.1,hz.2.trans htu⟩
  have hh := older_seed_global_coeff hal hlv hvu hm hxu hx hec hf hf0
    (fun t ht => by rw [he_eq t (Ioo_subset_Icc_self ht)]; exact hxd t ht)
    hforce (fun t ht => by rw [heInt l t hal ht.1 (ht.2.trans hvu)]; exact hbudget t ht)
  rwa [heInt a l le_rfl hal (hlv.le.trans hvu)] at hh

/-- Shell formulation: signed negative predecessor exposure is forced on
the interval to the left of a hot successor window. -/
theorem shell_signed_older_seed {μ T a l v u M B : ℝ} {Z : ℝ → L2} (j : ℕ)
    (hμ : 0 < μ) (hZ : IsPreterminalSolution μ T Z)
    (ha : 0 ≤ a) (hal : a ≤ l) (hlv : l < v) (hvu : v ≤ u) (hu : u < T)
    (hM : 0 < M) (hxu : Z u j ≤ 0)
    (hforce : ∀ t ∈ Icc l v, M^2 ≤ (Z t (j+1))^2)
    (hbudget : ∀ t ∈ Icc l v, (∫ z in l..t, -prev (Z z) j) ≤ B) :
    μ*M^2*(v-l)*Real.exp (-(∫ z in a..l, -prev (Z z) j)-B) ≤ -Z a j ∧
      0 < -Z a j ∧
      Real.log (μ*M^2*(v-l)/(-Z a j))-B ≤ ∫ z in a..l, -prev (Z z) j := by
  have hsub : Icc a u ⊆ Ico 0 T := fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hu⟩
  have hc (k : ℕ) : ContinuousOn (fun t => Z t k) (Icc a u) :=
    fun t ht => (hasDerivWithinAt_coord ((hZ t (hsub ht)).mono hsub) k).continuousWithinAt
  have hp : ContinuousOn (fun t => -prev (Z t) j) (Icc a u) := by
    cases j with
    | zero => simpa only [prev_zero, neg_zero] using (continuousOn_const : ContinuousOn (fun _ => (0:ℝ)) _)
    | succ j => exact (hc j).neg
  refine signed_older_seed (x := fun t => -Z t j) (f := fun t => μ*(Z t (j+1))^2) hal hlv hvu (mul_pos hμ (sq_pos_of_pos hM)) (neg_nonneg.mpr hxu)
    (hc j).neg hp (continuousOn_const.mul ((hc (j+1)).pow 2))
    (fun _ _ => mul_nonneg hμ.le (sq_nonneg _)) ?_ ?_ hbudget
  · intro t ht
    have hh := (hasDerivWithinAt_coord (hZ t (hsub (Ioo_subset_Icc_self ht))) j).hasDerivAt
      (Ico_mem_nhds (ha.trans_lt ht.1) (ht.2.trans hu))
    convert hh.neg using 1
    change -prev (Z t) j * -Z t j - μ*(Z t (j+1))^2 = -(F μ (Z t) j)
    rw [show F μ (Z t) j = Fseq μ (Z t) j from rfl, Fseq]
    ring
  · exact fun t ht => mul_le_mul_of_nonneg_left (hforce t ht) hμ.le

private theorem seed_site_energy {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) (z : L2) :
    (z j)^2 ≤ frozenTailEnergy μ j z := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  have hs' : Summable fun n : ℕ => μ^n*(z (j+n))^2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ hμ1) (sq_nonneg _)).trans_eq
        (one_mul _)) hs
  simpa [frozenTailEnergy] using hs'.le_tsum 0 (fun _ _ => by positivity)

private theorem seed_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 ≤ b^2 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hh
    have h' := mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (hb.trans_lt hh) hb)
    nlinarith only [h',h]
  · intro h
    exact pow_le_pow_left₀ ha h _

/-- To the left of a hot cone maximizer, the signed older shell has to
supply the logarithmic seed. The local budget on the intrinsic layer is
bounded by c, with no sign assumption on the older shell. -/
theorem proper_cone_left_signed_seed {μ T s S u C a c : ℝ} {Z : ℝ → L2} (j : ℕ)
    (hμ : 0 < μ) (hμ1 : μ < 1) (hZ : IsPreterminalSolution μ T Z)
    (hs : 0 ≤ s) (hu : u ∈ Ico s S) (hST : S ≤ T)
    (hCone : ∀ t ∈ Ico s S, ∀ n, properConeTail μ S Z t n ≤ C)
    (hbig : (1-μ)*C ≤ (S-u)^2*(Z u (j+1))^2)
    (hC : 0 < C) (hc : 0 < c) (hcP : 4*c ≤ Real.sqrt (1-μ))
    (hxu : Z u j ≤ 0)
    (hsa : s ≤ a) (hal : a ≤ u-c*(S-u)/Real.sqrt C) :
    0 < -Z a j ∧
      Real.log (μ*(1-μ)*c*Real.sqrt C/(4*(S-u)*(-Z a j)))-c ≤
        ∫ z in a..u-c*(S-u)/Real.sqrt C, -prev (Z z) j := by
  let m := 1-μ
  let A := S-u
  let R := Real.sqrt C
  let P := Real.sqrt m
  let D := c*A/R
  let l := u-D
  let W := P*R/(2*A)
  have hm : 0 < m := sub_pos.mpr hμ1
  have hA : 0 < A := sub_pos.mpr hu.2
  have hR0 : 0 < R := Real.sqrt_pos.2 hC
  have hP0 : 0 < P := Real.sqrt_pos.2 hm
  have hRs : R^2=C := Real.sq_sqrt hC.le
  have hPs : P^2=m := Real.sq_sqrt hm.le
  have hD : 0 < D := by dsimp [D]; positivity
  have hlu : l < u := by dsimp [l]; linarith
  have hW : 0 < W := by dsimp [W]; positivity
  have hsub : Icc l u ⊆ Ico s S := fun _ ht => ⟨hsa.trans (hal.trans ht.1),ht.2.trans_lt hu.2⟩
  have hsubT : Icc l u ⊆ Ico 0 T := fun _ ht => ⟨hs.trans (hsub ht).1,(hsub ht).2.trans_le hST⟩
  let Q := R/A
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hz (t : ℝ) (ht : t ∈ Icc l u) (n : ℕ) : |Z t n| ≤ Q := by
    have htS : 0 < S-t := sub_pos.mpr (hsub ht).2
    have hh := (mul_le_mul_of_nonneg_left (seed_site_energy hμ.le hμ1.le n (Z t))
      (sq_nonneg (S-t))).trans (hCone t (hsub ht) n)
    have hs1 : ((S-t)*|Z t n|)^2 ≤ R^2 := by
      rw [hRs, mul_pow, sq_abs]
      exact hh
    have hs2 := (seed_sq_le (mul_nonneg htS.le (abs_nonneg _)) hR0.le).1 hs1
    apply (le_div_iff₀ hA).2
    have hSA : A ≤ S-t := by dsimp [A]; linarith only [ht.2]
    nlinarith only [mul_le_mul_of_nonneg_right hSA (abs_nonneg (Z t n)),hs2]
  have hp (t : ℝ) (ht : t ∈ Icc l u) (n : ℕ) : |prev (Z t) n| ≤ Q := by
    cases n with
    | zero => simpa using hQ
    | succ n => exact hz t ht n
  have hd (t : ℝ) (ht : t ∈ Icc l u) (n : ℕ) :
      HasDerivWithinAt (fun t => Z t n)
        (μ*(Z t (n+1))^2-prev (Z t) n*(Z t n)) (Icc l u) t :=
    hasDerivWithinAt_coord ((hZ t (hsubT ht)).mono hsubT) n
  have hder (t : ℝ) (ht : t ∈ Icc l u) (n : ℕ) :
      ‖μ*(Z t (n+1))^2-prev (Z t) n*(Z t n)‖ ≤ 2*C/A^2 := by
    rw [Real.norm_eq_abs]
    have hsq := (seed_sq_le (abs_nonneg (Z t (n+1))) hQ).2 (hz t ht (n+1))
    rw [sq_abs] at hsq
    have hprod := mul_le_mul (hp t ht n) (hz t ht n) (abs_nonneg _) hQ
    calc
      _ ≤ |μ*(Z t (n+1))^2| + |prev (Z t) n*(Z t n)| := abs_sub _ _
      _ ≤ Q^2 + Q^2 := by
        rw [abs_of_nonneg (mul_nonneg hμ.le (sq_nonneg _)), abs_mul, pow_two Q]
        exact add_le_add ((mul_le_mul_of_nonneg_right hμ1.le (sq_nonneg _)).trans
          (by simpa [pow_two] using hsq)) hprod
      _ = _ := by dsimp [Q]; rw [div_pow,hRs]; ring
  have hlarge : P*R/A ≤ |Z u (j+1)| := by
    have hh : (P*R)^2 ≤ (A*|Z u (j+1)|)^2 := by
      rw [mul_pow, hPs, hRs, mul_pow, sq_abs]
      exact hbig
    have hh' := (seed_sq_le (mul_nonneg hP0.le hR0.le)
      (mul_nonneg hA.le (abs_nonneg _))).1 hh
    exact (div_le_iff₀ hA).2 (by simpa only [mul_comm A] using hh')
  have hw (t : ℝ) (ht : t ∈ Icc l u) : W ≤ |Z t (j+1)| := by
    have hh := (convex_Icc l u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => hd t ht (j+1)) (fun t ht => hder t ht (j+1)) ht ⟨hlu.le,le_rfl⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hh
    have htD : u-t ≤ D := by
      have ht' : u-D ≤ t := ht.1
      linarith
    have hDis := hh.trans (mul_le_mul_of_nonneg_left htD
      (show 0 ≤ 2*C/A^2 from by positivity))
    have hCalc : 2*C/A^2*D = 2*c*R/A := by
      dsimp [D]
      rw [← hRs]
      field_simp
    rw [hCalc] at hDis
    have hcW : 2*c*R/A ≤ W := by
      dsimp [W]
      rw [div_le_div_iff₀ hA (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hcP (show 0 ≤ R*A from by positivity)]
    have hh' := abs_sub_abs_le_abs_sub (Z u (j+1)) (Z t (j+1))
    have hEq : P*R/A = 2*W := by dsimp [W]; field_simp
    linarith only [hlarge,hDis,hcW,hh',hEq]
  have hcoeff : ContinuousOn (fun t => -prev (Z t) j) (Icc l u) := by
    cases j with
    | zero => simpa only [prev_zero,neg_zero] using (continuousOn_const :
      ContinuousOn (fun _ => (0:ℝ)) _)
    | succ k => exact fun t ht => (hd t ht k).neg.continuousWithinAt
  have hbudget (t : ℝ) (ht : t ∈ Icc l u) : (∫ z in l..t, -prev (Z z) j) ≤ c := by
    have hmon := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((hcoeff.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (continuous_const.intervalIntegrable l t : IntervalIntegrable (fun _ => Q) volume l t)
      (fun z hz => (neg_le_abs _).trans (hp z ⟨hz.1,hz.2.trans ht.2⟩ j))
    rw [intervalIntegral.integral_const,smul_eq_mul] at hmon
    have htD : t-l ≤ D := by
      have hl : l = u-D := rfl
      linarith only [ht.2,hl]
    have hDQ : D*Q = c := by dsimp [D,Q]; field_simp
    exact hmon.trans ((mul_le_mul_of_nonneg_right htD hQ).trans_eq hDQ)
  have hseed := shell_signed_older_seed j hμ hZ (hs.trans hsa) hal hlu le_rfl
    (hu.2.trans_le hST) hW hxu
    (fun t ht => (seed_sq_le hW.le (abs_nonneg _)).2 (hw t ht) |>.trans_eq (sq_abs _))
    hbudget
  refine ⟨hseed.2.1,?_⟩
  have he : μ*W^2*(u-l)/(-Z a j) = μ*m*c*R/(4*A*(-Z a j)) := by
    rw [show u-l=D by dsimp [l]; ring]
    dsimp [W,D]
    rw [div_pow,mul_pow,hPs,hRs]
    rw [← hRs]
    have hza : Z a j ≠ 0 := by
      intro hh
      have hneg := hseed.2.1
      rw [hh,neg_zero] at hneg
      exact (lt_irrefl 0) hneg
    field_simp
    ring
  rw [he] at hseed
  exact hseed.2.2

private theorem seed_frozen_le_norm {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) (z : L2) :
    frozenTailEnergy μ j z ≤ ‖z‖^2 := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  have hPt (n : ℕ) : μ^n*(z (j+n))^2 ≤ (z (j+n))^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ hμ1) (sq_nonneg _)).trans_eq (one_mul _)
  have hs' : Summable fun n : ℕ => μ^n*(z (j+n))^2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hPt hs
  have ht := hs'.tsum_le_tsum hPt hs
  have hh := (summable_sq z).sum_add_tsum_nat_add j
  have hq : 0 ≤ ∑ n ∈ Finset.range j, (z n)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold frozenTailEnergy
  rw [norm_sq_eq_tsum,←hh]
  simpa only [Nat.add_comm j] using ht.trans (le_add_of_nonneg_left hq)

/-- Arbitrarily large signed older-shell loading precedes a remote exact cone
maximum in any hypothetical noncontinuable solution. The left endpoint is
the fixed proper time s, not a moving endpoint chosen using the shell load. -/
theorem nonextendible_remote_exact_max_signed_seed {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (L K G : ℝ) :
    let c := Real.sqrt (1-μ)/4
    ∃ S ∈ Ioo s T, ∃ u ∈ Ico s S, ∃ j ≥ N,
      let C := properConeSup μ s S Z
      L < C ∧ properConeTail μ S Z u (j+1) = C ∧
      K < (∫ t in u-(S-u)..u, negPart (Z t) j) ∧
      K < (∫ t in u..u+(S-u)/2, shellPos (Z t) j) ∧
      0 < -Z s j ∧
      s ≤ u-c*(S-u)/Real.sqrt C ∧
      G < ∫ z in s..u-c*(S-u)/Real.sqrt C, -prev (Z z) j := by
  let c := Real.sqrt (1-μ)/4
  let w := (s+T)/2
  let R₀ := max 1 ‖Z s‖
  let Q := Real.exp (G+c+1)
  have hc : 0 < c := div_pos (Real.sqrt_pos.2 (sub_pos.mpr hμ1)) (by norm_num)
  have hcP : 4*c ≤ Real.sqrt (1-μ) := by dsimp [c]; linarith
  have hwT : w < T := by dsimp [w]; linarith only [hs.2]
  have hsw : s < w := by dsimp [w]; linarith only [hs.2]
  have hT : 0 < T := hs.1.trans_lt hs.2
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hQ : 0 < Q := Real.exp_pos _
  have hhc (b : ℝ) (hb : b < T) : ContinuousOn Z (Icc s b) := fun t ht =>
    ((hZ t ⟨hs.1.trans ht.1,ht.2.trans_lt hb⟩).mono
      (show Icc s b ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hb⟩)).continuousWithinAt
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn (hhc w hwT)
  have hws : 0 < w-s := sub_pos.mpr hsw
  have hm : 0 < 1-μ := sub_pos.mpr hμ1
  let F := max (c*T/(w-s)) (4*T*R₀*Q/(μ*(1-μ)*c))
  have hF : 0 ≤ F := (show 0 ≤ c*T/(w-s) from by positivity).trans (le_max_left _ _)
  let Threshold := max (max 1 L) (max (F^2) (T^2*E^2))
  obtain ⟨S,hS,u,hu,j,hj,hC,hmax,h₁,_,hbig,hn,hp⟩ :=
    nonextendible_remote_exact_max_two_sided_exposure hμ hμ1 hs hZ hNo N Threshold K
  let C := properConeSup μ s S Z
  have hCpos : 0 < C := zero_lt_one.trans_le
    ((le_max_left (1:ℝ) L).trans ((le_max_left _ _).trans hC.le))
  have hwu : w < u := by
    by_contra! huw
    have hEn : ‖Z u‖ ≤ E := hE u ⟨hu.1,huw⟩
    have hA : 0 ≤ S-u := sub_nonneg.mpr hu.2.le
    have hAT : S-u ≤ T := by linarith only [hS.2,hs.1.trans hu.1]
    have hN := mul_le_mul (pow_le_pow_left₀ hA hAT 2)
      ((seed_frozen_le_norm hμ.le hμ1.le (j+1) (Z u)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hEn 2))
      (tsum_nonneg fun _ => by positivity) (sq_nonneg T)
    have hcee : properConeTail μ S Z u (j+1) ≤ T^2*E^2 := hN
    have hCearly : C ≤ T^2*E^2 := by rw [hmax] at hcee; exact hcee
    exact (not_lt_of_ge hCearly) (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hC)
  have hFR : F ≤ Real.sqrt C := (seed_sq_le hF (Real.sqrt_nonneg _)).1 (by
    rw [Real.sq_sqrt hCpos.le]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hC.le)
  let A := S-u
  have hA : 0 < A := sub_pos.mpr hu.2
  have hAT : A ≤ T := by dsimp [A]; linarith only [hS.2,hs.1.trans hu.1]
  have hD : c*A/Real.sqrt C ≤ w-s := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hCpos)).2
    have hh := (div_le_iff₀ (sub_pos.mpr hsw)).1 ((le_max_left _ _).trans hFR)
    nlinarith only [mul_le_mul_of_nonneg_left hAT hc.le,hh]
  have hal : s ≤ u-c*A/Real.sqrt C := by linarith only [hD,hwu]
  have hz : Z u j ≤ 0 := (neg_pos.mp
    (pos_of_mul_pos_right (zero_lt_one.trans_le h₁) hA.le)).le
  have hctrl := (proper_cone_sup_controls hμ.le hμ1.le hS.1 (hhc S hS.2)).2
  have hseed := proper_cone_left_signed_seed j hμ hμ1 hZ hs.1 hu hS.2.le hctrl
    (by simpa [mul_pow] using hbig) hCpos hc hcP hz le_rfl hal
  have hRj : -Z s j ≤ R₀ := ((neg_le_abs _).trans (abs_apply_le _ _)).trans (le_max_right _ _)
  have hZs : 0 < -Z s j := hseed.1
  have hArg : Q ≤ μ*(1-μ)*c*Real.sqrt C/(4*A*(-Z s j)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*A*(-Z s j))).2
    have hh := (div_le_iff₀ (by positivity : 0 < μ*(1-μ)*c)).1 ((le_max_right _ _).trans hFR)
    have hh' := mul_le_mul hAT hRj hseed.1.le hT.le
    nlinarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ 4*Q from by positivity),hh]
  have hlog := Real.log_le_log hQ hArg
  have hQlog : Real.log Q = G+c+1 := Real.log_exp _
  refine ⟨S,hS,u,hu,j,hj,((le_max_right _ _).trans (le_max_left _ _)).trans_lt hC,
    hmax,hn,hp,hseed.1,hal,?_⟩
  linarith only [hlog,hQlog,hseed.2]

end Obukhov
