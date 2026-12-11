import Obukhov.TwoSidedAgeObstruction

open Set
namespace Obukhov

private theorem fast_site_energy {μ : ℝ} (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (j : ℕ) (z : L2) :
    (z j)^2 ≤ frozenTailEnergy μ j z := by
  have hs : Summable fun n : ℕ => (z (j+n))^2 := by
    simpa [Nat.add_comm j] using (summable_nat_add_iff j).2 (summable_sq z)
  have hs' : Summable fun n : ℕ => μ^n*(z (j+n))^2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ hμ1) (sq_nonneg _)).trans_eq
        (one_mul _)) hs
  simpa [frozenTailEnergy] using hs'.le_tsum 0 (fun _ _ => by positivity)

private theorem fast_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 ≤ b^2 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hh
    have h' := mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (hb.trans_lt hh) hb)
    nlinarith only [h',h]
  · intro h
    exact pow_le_pow_left₀ ha h _

/-- A fast flip near an exact cone maximum, under just its two quantitative
coordinate consequences. The successor stays macroscopically large for the
whole window in which the central coordinate reaches zero. -/
theorem proper_cone_fast_flip {μ T s S u C : ℝ} {Z : ℝ → L2} (j : ℕ)
    (hμ : 0 < μ) (hμ1 : μ < 1) (hZ : IsPreterminalSolution μ T Z)
    (hs : 0 ≤ s) (hu : u ∈ Ico s S) (hST : S ≤ T)
    (hCone : ∀ t ∈ Ico s S, ∀ n, properConeTail μ S Z t n ≤ C)
    (hsmall : (S-u)*(-Z u j) ≤ 1/(1-μ)) (hneg : Z u j < 0)
    (hbig : (1-μ)*C ≤ (S-u)^2*(Z u (j+1))^2) :
    let B := 16/(μ*(1-μ)^2)
    B ≤ Real.sqrt C → 2*B ≤ C → 16*B ≤ Real.sqrt (1-μ)*Real.sqrt C →
    ∃ v ∈ Ioc u (u+B*(S-u)/C), Z v j = 0 ∧
      ∀ t ∈ Icc u (u+B*(S-u)/C),
        Real.sqrt (1-μ)*Real.sqrt C/(2*(S-u)) ≤ |Z t (j+1)| := by
  let m := 1-μ
  let A := S-u
  let B := 16/(μ*m^2)
  let R := Real.sqrt C
  let P := Real.sqrt m
  let D := B*A/C
  let b := u+D
  change B ≤ R → 2*B ≤ C → 16*B ≤ P*R →
    ∃ v ∈ Ioc u b, Z v j = 0 ∧ ∀ t ∈ Icc u b, P*R/(2*A) ≤ |Z t (j+1)|
  intro hR hC hRP
  have hm : 0 < m := sub_pos.mpr hμ1
  have hA : 0 < A := sub_pos.mpr hu.2
  have hB : 0 < B := by dsimp [B]; exact div_pos (by norm_num) (mul_pos hμ (sq_pos_of_pos (sub_pos.mpr hμ1)))
  have hC0 : 0 < C := (mul_pos (by norm_num : (0:ℝ) < 2) hB).trans_le hC
  have hR0 : 0 < R := Real.sqrt_pos.2 hC0
  have hP0 : 0 < P := Real.sqrt_pos.2 hm
  have hRs : R^2=C := Real.sq_sqrt hC0.le
  have hPs : P^2=m := Real.sq_sqrt hm.le
  have hD : 0 < D := by dsimp [D]; positivity
  have hDA : D ≤ A/2 := by
    dsimp [D]
    apply (div_le_iff₀ hC0).2
    nlinarith only [mul_le_mul_of_nonneg_right hC hA.le]
  have hub : u < b := by dsimp [b]; linarith
  have hbS : b < S := by dsimp [b]; change 0 < S-u at hA; change D ≤ (S-u)/2 at hDA; linarith
  have hsub : Icc u b ⊆ Ico s S := fun _ ht => ⟨hu.1.trans ht.1, ht.2.trans_lt hbS⟩
  have hsubT : Icc u b ⊆ Ico 0 T :=
    fun _ ht => ⟨hs.trans (hsub ht).1, (hsub ht).2.trans_le hST⟩
  have hz (t : ℝ) (ht : t ∈ Icc u b) (n : ℕ) :
      |Z t n| ≤ 2*R/A := by
    have htS : 0 < S-t := sub_pos.mpr (hsub ht).2
    have hh := (mul_le_mul_of_nonneg_left (fast_site_energy hμ.le hμ1.le n (Z t))
      (sq_nonneg (S-t))).trans (hCone t (hsub ht) n)
    have hs1 : ((S-t)*|Z t n|)^2 ≤ R^2 := by
      rw [hRs, mul_pow, sq_abs]
      exact hh
    have hs2 := (fast_sq_le (mul_nonneg htS.le (abs_nonneg _)) hR0.le).1 hs1
    apply (le_div_iff₀ hA).2
    have hSA : A ≤ 2*(S-t) := by
      have ht' : t ≤ u+D := ht.2
      change D ≤ (S-u)/2 at hDA
      dsimp [A]
      linarith
    have hh' := mul_le_mul_of_nonneg_right hSA (abs_nonneg (Z t n))
    nlinarith only [hh',hs2]
  let M := 2*R/A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hprev (t : ℝ) (ht : t ∈ Icc u b) (n : ℕ) : |prev (Z t) n| ≤ M := by
    cases n with
    | zero => simpa using hM
    | succ n => exact hz t ht n
  have hd (t : ℝ) (ht : t ∈ Icc u b) (n : ℕ) :
      HasDerivWithinAt (fun t => Z t n)
        (μ*(Z t (n+1))^2-prev (Z t) n*(Z t n)) (Icc u b) t :=
    hasDerivWithinAt_coord ((hZ t (hsubT ht)).mono hsubT) n
  have hder (t : ℝ) (ht : t ∈ Icc u b) (n : ℕ) :
      ‖μ*(Z t (n+1))^2-prev (Z t) n*(Z t n)‖ ≤ 8*C/A^2 := by
    rw [Real.norm_eq_abs]
    have hsq := (fast_sq_le (abs_nonneg (Z t (n+1))) hM).2 (hz t ht (n+1))
    rw [sq_abs] at hsq
    have hprod := mul_le_mul (hprev t ht n) (hz t ht n) (abs_nonneg _) hM
    calc
      _ ≤ |μ*(Z t (n+1))^2| + |prev (Z t) n*(Z t n)| := abs_sub _ _
      _ ≤ M^2 + M^2 := by
        rw [abs_of_nonneg (mul_nonneg hμ.le (sq_nonneg _)), abs_mul, pow_two M]
        exact add_le_add ((mul_le_mul_of_nonneg_right hμ1.le (sq_nonneg _)).trans
          (by simpa [pow_two] using hsq)) hprod
      _ = _ := by
        dsimp [M]
        rw [← hRs]
        field_simp
        ring
  have hlarge : P*R/A ≤ |Z u (j+1)| := by
    have hh : (P*R)^2 ≤ (A*|Z u (j+1)|)^2 := by
      rw [mul_pow, hPs, hRs, mul_pow, sq_abs]
      exact hbig
    have hh' := (fast_sq_le (mul_nonneg hP0.le hR0.le)
      (mul_nonneg hA.le (abs_nonneg _))).1 hh
    exact (div_le_iff₀ hA).2 (by simpa only [mul_comm A] using hh')
  have hw (t : ℝ) (ht : t ∈ Icc u b) : P*R/(2*A) ≤ |Z t (j+1)| := by
    have hh := (convex_Icc u b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => hd v hv (j+1)) (fun v hv => hder v hv (j+1)) ⟨le_rfl,hub.le⟩ ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
    have hdist := hh.trans (mul_le_mul_of_nonneg_left (show t-u ≤ D by
      have ht' : t ≤ u+D := ht.2
      linarith) (show 0 ≤ 8*C/A^2 from by positivity))
    have hcalc : (8*C/A^2)*D = 8*B/A := by dsimp [D]; field_simp
    rw [hcalc] at hdist
    have htail : |Z u (j+1)| ≤ |Z t (j+1)| + |Z t (j+1)-Z u (j+1)| := by
      have hh' := abs_sub_abs_le_abs_sub (Z u (j+1)) (Z t (j+1))
      rw [abs_sub_comm] at hh'
      linarith
    have hhalf : 8*B/A ≤ P*R/(2*A) := by
      rw [div_le_div_iff₀ hA (mul_pos (by norm_num) hA)]
      have hh' := mul_le_mul_of_nonneg_right hRP hA.le
      nlinarith only [hh']
    have heq : P*R/A = 2*(P*R/(2*A)) := by field_simp
    linarith only [hlarge, hdist,hhalf,htail,heq]
  let E := μ*m*C/(4*A^2)
  have hE : 0 < E := by dsimp [E]; positivity
  have hforce (t : ℝ) (ht : t ∈ Icc u b) : E ≤ μ*(Z t (j+1))^2 := by
    have hh := (fast_sq_le (by positivity : 0 ≤ P*R/(2*A)) (abs_nonneg _)).2 (hw t ht)
    rw [sq_abs] at hh
    have heq : E = μ*(P*R/(2*A))^2 := by
      dsimp [E]
      rw [div_pow, mul_pow, hPs, hRs]
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hh hμ.le
  let x := fun t => -Z t j
  let K := E/2
  have hx₀ : 0 < x u := neg_pos.mpr hneg
  have hxM : x u ≤ 1/(m*A) := by
    apply (le_div_iff₀ (mul_pos hm hA)).2
    have hh := (le_div_iff₀ hm).1 hsmall
    nlinarith only [hh]
  have hdom : M*(1/(m*A)) ≤ K := by
    have hBB : B*(μ*m^2)=16 := by dsimp [B]; field_simp
    have hh' := mul_le_mul_of_nonneg_right hR (show 0 ≤ μ*m^2 from by positivity)
    have hh : 16 ≤ R*(μ*m^2) := hBB ▸ hh'
    have hprod : 16 * R ≤ μ*m^2*C := calc
      _ ≤ (R*(μ*m^2))*R := mul_le_mul_of_nonneg_right hh hR0.le
      _ = μ*m^2*C := by rw [← hRs]; ring
    dsimp [M,K,E]
    field_simp
    nlinarith only [hprod]
  let L := fun t => x u - (K/2)*(t-u)
  have hLd (t : ℝ) : HasDerivAt L (-(K/2)) t := by
    have hh := ((hasDerivAt_id t).sub_const u).const_mul (K/2)
    simpa [L] using (hasDerivAt_const t (x u)).sub hh
  have hxd (t : ℝ) (ht : t ∈ Icc u b) :
      HasDerivWithinAt x (-prev (Z t) j*x t-μ*(Z t (j+1))^2) (Icc u b) t := by
    convert (hd t ht j).neg using 1
    simp [x]
  have hxc : ContinuousOn x (Icc u b) := fun t ht => (hxd t ht).continuousWithinAt
  have hLf : x b ≤ L b := image_le_of_deriv_right_lt_deriv_boundary hxc
    (fun t ht => (hxd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (by simp [L]) hLd (fun t ht he => by
      have hkt : 0 < K := by dsimp [K]; positivity
      by_cases hxt : 0 ≤ x t
      · have hxu : x t ≤ x u := by
          rw [he]
          exact sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1))
        have hpneg := (neg_le_abs (prev (Z t) j)).trans (hprev t (Ico_subset_Icc_self ht) j)
        have hm1 := mul_le_mul_of_nonneg_right hpneg hxt
        have hm2 := mul_le_mul_of_nonneg_left (hxu.trans hxM) hM
        linarith only [hm1,hm2,hdom,hforce t (Ico_subset_Icc_self ht),hkt,show K=E/2 from rfl]
      · have hxt' : x t < 0 := lt_of_not_ge hxt
        have hxabs : -x t ≤ 1/(m*A) := by
          rw [he]
          dsimp [L]
          have hDt : t-u ≤ D := by
            have ht' : t < u+D := ht.2
            linarith
          have hcD : (K/2)*D = 1/(m*A) := by
            dsimp [K,E,D,B]
            field_simp
            ring
          linarith only [mul_le_mul_of_nonneg_left hDt (by positivity : 0 ≤ K/2),hcD,hx₀]
        have hp := (le_abs_self (prev (Z t) j)).trans (hprev t (Ico_subset_Icc_self ht) j)
        have hm1 := mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr hxt'.le)
        have hm2 := mul_le_mul_of_nonneg_left hxabs hM
        linarith only [hm1,hm2,hdom,hforce t (Ico_subset_Icc_self ht),hkt,show K=E/2 from rfl])
    ⟨hub.le,le_rfl⟩
  have hzero : x b ≤ 0 := by
    have hcD : (K/2)*D = 1/(m*A) := by
      dsimp [K,E,D,B]
      field_simp
      ring
    have hbD : b-u = D := by dsimp [b]; ring
    dsimp [L] at hLf
    rw [hbD, hcD] at hLf
    linarith only [hLf,hxM]
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' hub.le hxc (show (0:ℝ) ∈ Icc (x b) (x u)
    from ⟨hzero,hx₀.le⟩)
  refine ⟨v, ⟨lt_of_le_of_ne hv.1 ?_, hv.2⟩, neg_eq_zero.mp hv0, hw⟩
  intro hvu
  rw [← hvu] at hv0
  exact hx₀.ne' hv0

/-- The remote exact-maximizer obstruction can be witnessed at maxima followed
by a zero on the faster inverse-cone clock. The two original age loads are
retained; the result does not assert that these configurations are impossible. -/
theorem nonextendible_remote_exact_max_fast_flip {μ T s : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (N : ℕ) (L K : ℝ) :
    let B := 16/(μ*(1-μ)^2)
    ∃ S ∈ Ioo s T, ∃ u ∈ Ico s S, ∃ j ≥ N,
      let C := properConeSup μ s S Z
      L < C ∧ properConeTail μ S Z u (j+1) = C ∧
      1 ≤ (S-u)*(-Z u j) ∧ (S-u)*(-Z u j) ≤ (1-μ)⁻¹ ∧
      (1-μ)*C ≤ ((S-u)*Z u (j+1))^2 ∧
      K < (∫ t in u-(S-u)..u, negPart (Z t) j) ∧
      K < (∫ t in u..u+(S-u)/2, shellPos (Z t) j) ∧
      ∃ v ∈ Ioc u (u+B*(S-u)/C), Z v j = 0 ∧
        ∀ t ∈ Icc u (u+B*(S-u)/C),
          Real.sqrt (1-μ)*Real.sqrt C/(2*(S-u)) ≤ |Z t (j+1)| := by
  let B := 16/(μ*(1-μ)^2)
  let P := Real.sqrt (1-μ)
  let Q := max (max L (2*B)) (max (B^2) ((16*B/P)^2))
  have hB : 0 < B := by dsimp [B]; exact div_pos (by norm_num) (mul_pos hμ (sq_pos_of_pos (sub_pos.mpr hμ1)))
  have hP : 0 < P := Real.sqrt_pos.2 (sub_pos.mpr hμ1)
  obtain ⟨S,hS,u,hu,j,hj,hC,hm,ha,ha',hb,hneg,hpos⟩ :=
    nonextendible_remote_exact_max_two_sided_exposure hμ hμ1 hs hZ hNo N Q K
  let C := properConeSup μ s S Z
  have hC' : Q < C := hC
  have h2B : 2*B ≤ C := ((le_max_right L (2*B)).trans (le_max_left _ _)).trans hC'.le
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ 2*B).trans h2B
  have hB2 : B^2 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC'.le
  have hP2 : (16*B/P)^2 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC'.le
  have hR := (fast_sq_le hB.le (Real.sqrt_nonneg C)).1 (by simpa [Real.sq_sqrt hC0] using hB2)
  have hRP : 16*B ≤ P*Real.sqrt C := by
    have hh := (fast_sq_le (div_nonneg (by positivity : 0 ≤ 16*B) hP.le)
      (Real.sqrt_nonneg C)).1 (by simpa [Real.sq_sqrt hC0] using hP2)
    exact mul_comm (√C) P ▸ (div_le_iff₀ hP).1 hh
  have hZS : ContinuousOn Z (Icc s S) := fun t ht => ((hZ t
    ⟨hs.1.trans ht.1,ht.2.trans_lt hS.2⟩).mono
      (show Icc s S ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
  have hctrl := (proper_cone_sup_controls hμ.le hμ1.le hS.1 hZS).2
  have hz : Z u j < 0 := neg_pos.mp
    (pos_of_mul_pos_right (zero_lt_one.trans_le ha) (sub_nonneg.mpr hu.2.le))
  have hh := proper_cone_fast_flip j hμ hμ1 hZ hs.1 hu hS.2.le hctrl
    (by simpa [one_div] using ha') hz (by simpa [mul_pow] using hb) hR h2B hRP
  exact ⟨S,hS,u,hu,j,hj,((le_max_left _ _).trans (le_max_left _ _)).trans_lt hC',hm,
    ha,ha',hb,hneg,hpos,hh⟩

end Obukhov
