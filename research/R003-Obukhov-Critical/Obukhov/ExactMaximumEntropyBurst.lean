import Obukhov.UpstreamEntropyBurst
import Obukhov.PeakSeedDebt
import Obukhov.TwoSidedAgeObstruction

open Set Filter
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

/-- Intrinsic-window log burst under the cone and the exact maximizer's
coordinate bounds. The scale hypotheses are linear in the intrinsic clock
coefficient, and in the dimensionless regularized predecessor size. -/
theorem proper_cone_entropy_burst {μ T s S u C c ε r w : ℝ} {Z : ℝ → L2} (k : ℕ)
    (hμ : 0 < μ) (hμ1 : μ < 1) (hZ : IsPreterminalSolution μ T Z)
    (hs : 0 ≤ s) (hu : u ∈ Ico s S) (hST : S ≤ T)
    (hCone : ∀ t ∈ Ico s S, ∀ n, properConeTail μ S Z t n ≤ C)
    (hsmall : (S-u)*|Z u (k+1)| ≤ 1/(1-μ))
    (hbig : (1-μ)*C ≤ (S-u)^2*(Z u (k+2))^2)
    (hC0 : 1 ≤ C) (hc : 0 < c) (hc2 : c ≤ 1/2)
    (hε : 0 < ε) (hr : 0 < r) (hw : 0 < w)
    (hcP : 16*c ≤ Real.sqrt (1-μ))
    (hcRP : 64*w*c ≤ r*Real.sqrt (1-μ))
    (hstart : 8*w*(1/(1-μ)+ε*(S-u)) ≤ r*Real.sqrt (1-μ)*Real.sqrt C) :
    r^2*(1-μ)/(128*w) *
        Real.log (1+8*c*Real.sqrt C/(1/(1-μ)+ε*(S-u))) ≤
      ∫ t in u..u+c*(S-u)/Real.sqrt C, upstreamEntropyDensity r w ε k (Z t) := by
  let m := 1-μ
  let A := S-u
  let R := Real.sqrt C
  let P := Real.sqrt m
  let D := c*A/R
  let b := u+D
  have hm : 0 < m := sub_pos.mpr hμ1
  have hA : 0 < A := sub_pos.mpr hu.2
  have hCpos : 0 < C := zero_lt_one.trans_le hC0
  have hR0 : 0 < R := Real.sqrt_pos.2 hCpos
  have hP0 : 0 < P := Real.sqrt_pos.2 hm
  have hRs : R^2=C := Real.sq_sqrt hCpos.le
  have hPs : P^2=m := Real.sq_sqrt hm.le
  have hD : 0 < D := by dsimp [D]; positivity
  have hDA : D ≤ A/2 := by
    -- The intrinsic clock fits strictly inside the proper horizon.
    dsimp [D]
    apply (div_le_iff₀ hR0).2
    have hh := mul_le_mul_of_nonneg_right hc2 hA.le
    have hRone : 1 ≤ R := (fast_sq_le zero_le_one hR0.le).1 (by
      rw [one_pow,hRs]; exact hC0)
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hRone) hA.le]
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
  have hlarge : P*R/A ≤ |Z u (k+2)| := by
    have hh : (P*R)^2 ≤ (A*|Z u (k+2)|)^2 := by
      rw [mul_pow, hPs, hRs, mul_pow, sq_abs]
      exact hbig
    have hh' := (fast_sq_le (mul_nonneg hP0.le hR0.le)
      (mul_nonneg hA.le (abs_nonneg _))).1 hh
    exact (div_le_iff₀ hA).2 (by simpa only [mul_comm A] using hh')
  let L := 8*C/A^2
  let K := 1/(m*A)+ε
  let Y := P*R/(2*A)
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hLD : L*D = 8*c*R/A := by
    dsimp [L,D]
    rw [← hRs]
    field_simp
  have hdis (t : ℝ) (ht : t ∈ Icc u b) (n : ℕ) : |Z t n-Z u n| ≤ L*(t-u) := by
    have hh := (convex_Icc u b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => hd v hv n) (fun v hv => hder v hv n) ⟨le_rfl,hub.le⟩ ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hh
  have huSmall : |Z u (k+1)| ≤ 1/(m*A) := by
    apply (le_div_iff₀ (mul_pos hm hA)).2
    nlinarith only [(le_div_iff₀ hm).1 hsmall]
  have hcap (t : ℝ) (ht : t ∈ Icc u b) : |Z t (k+1)|+ε ≤ K+L*(t-u) := by
    have hh := abs_sub_abs_le_abs_sub (Z t (k+1)) (Z u (k+1))
    dsimp [K]
    linarith only [hh,hdis t ht (k+1),huSmall]
  have hYt (t : ℝ) (ht : t ∈ Icc u b) : Y ≤ |Z t (k+2)| := by
    have htD : t-u ≤ D := by
      have hh : t ≤ u+D := ht.2
      linarith
    have hdB := (hdis t ht (k+2)).trans (mul_le_mul_of_nonneg_left htD hL.le)
    rw [hLD] at hdB
    have hh := abs_sub_abs_le_abs_sub (Z u (k+2)) (Z t (k+2))
    rw [abs_sub_comm] at hh
    have hf : 8*c*R/A ≤ Y := by
      dsimp [Y]
      rw [div_le_div_iff₀ hA (by positivity)]
      have hh' := mul_le_mul_of_nonneg_right hcP (show 0 ≤ R*A from by positivity)
      nlinarith only [hh']
    have he : P*R/A = 2*Y := by dsimp [Y]; field_simp
    linarith only [hf,hh,hdB,hlarge,he]
  have hhot (t : ℝ) (ht : t ∈ Icc u b) :
      2*w*(|Z t (k+1)|+ε) ≤ r*|Z t (k+2)| := by
    have htD : t-u ≤ D := by
      have hh : t ≤ u+D := ht.2
      linarith
    have hYeq : r*Y/2 = (r*P*R)/(4*A) := by
      dsimp [Y]
      field_simp; ring
    have hstart' : 2*w*K ≤ r*Y/2 := by
      have hKA : K*A = 1/m+ε*A := by dsimp [K]; field_simp
      have hh : 8*w*(K*A) ≤ r*P*R := by rw [hKA]; exact hstart
      rw [hYeq,le_div_iff₀ (by positivity)]
      nlinarith only [hh]
    have hLD' : 2*w*(L*D) ≤ r*Y/2 := by
      rw [hLD]
      have hh := mul_le_mul_of_nonneg_right hcRP (show 0 ≤ R from hR0.le)
      rw [hYeq,←mul_div_assoc,div_le_div_iff₀ hA (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hh hA.le]
    have hh := mul_le_mul_of_nonneg_left ((hcap t ht).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left htD hL.le) K))
      (show 0 ≤ 2*w from by positivity)
    have hh' := mul_le_mul_of_nonneg_left (hYt t ht) hr.le
    linarith only [hh,hh',hLD',hstart']
  have he := entropy_burst_of_linear_predecessor hub.le hr hw hε hK hL hY.le k
    (U := fun t => Z t) (fun j t ht => (hd t ht j).continuousWithinAt) hYt hcap hhot
  have hcoef : r^2*Y^2/(4*w*L) = r^2*m/(128*w) := by
    dsimp [Y,L]
    rw [div_pow,mul_pow,hPs,hRs]
    field_simp
    ring
  have ht : b-u = D := by dsimp [b]; ring
  have harg : L*(b-u)/K = 8*c*R/(1/m+ε*A) := by
    rw [ht,hLD]
    have hKA : K*A = 1/m+ε*A := by dsimp [K]; field_simp
    rw [← hKA,div_div,mul_comm A K]
  rw [hcoef,harg] at he
  exact he

/-- A hypothetical noncontinuable solution deposits arbitrarily large
single-shell entropy at remote exact cone maxima. The integration interval
shrinks with the inverse square root of the cone height. -/
theorem nonextendible_remote_exact_max_entropy_burst {μ T s ε r w : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (hε : 0 < ε) (hr : 0 < r) (hw : 0 < w) (N : ℕ) (L K G : ℝ) :
    let c := min (1/2) (min (Real.sqrt (1-μ)/16) (r*Real.sqrt (1-μ)/(64*w)))
    ∃ S ∈ Ioo s T, ∃ u ∈ Ico s S, ∃ k ≥ N,
      let C := properConeSup μ s S Z
      L < C ∧ properConeTail μ S Z u (k+2) = C ∧
      K < (∫ t in u-(S-u)..u, negPart (Z t) (k+1)) ∧
      K < (∫ t in u..u+(S-u)/2, shellPos (Z t) (k+1)) ∧
      G < ∫ t in u..u+c*(S-u)/Real.sqrt C, upstreamEntropyDensity r w ε k (Z t) := by
  let P := Real.sqrt (1-μ)
  let c := min (1/2) (min (P/16) (r*P/(64*w)))
  let H := 1/(1-μ)+ε*T
  let Q := r^2*(1-μ)/(128*w)
  let J := Real.exp ((G+1)/Q)
  let M := max (8*w*H/(r*P)) (J*H/(8*c))
  have hm : 0 < 1-μ := sub_pos.mpr hμ1
  have hP : 0 < P := Real.sqrt_pos.2 hm
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc2 : c ≤ 1/2 := min_le_left _ _
  have hcP : 16*c ≤ P := by
    have hc' : c ≤ P/16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by norm_num : (0:ℝ)<16)).1 hc']
  have hcRP : 64*w*c ≤ r*P := by
    have hc' : c ≤ r*P/(64*w) := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 64*w)).1 hc']
  have hT : 0 < T := hs.1.trans_lt hs.2
  have hH : 0 < H := by dsimp [H]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hJ : 0 < J := Real.exp_pos _
  have hM : 0 ≤ M := (show 0 ≤ 8*w*H/(r*P) from by positivity).trans (le_max_left _ _)
  obtain ⟨S,hS,u,hu,j,hj,hC,hmax,h1,hsmall,hbig,hn,hp⟩ :=
    nonextendible_remote_exact_max_two_sided_exposure hμ hμ1 hs hZ hNo (N+1)
      (max (max 1 L) (M^2)) K
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let C := properConeSup μ s S Z
  have hC1 : 1 ≤ C := (le_max_left (1:ℝ) L).trans ((le_max_left _ _).trans hC.le)
  have hMR : M ≤ Real.sqrt C := (fast_sq_le hM (Real.sqrt_nonneg _)).1 (by
    rw [Real.sq_sqrt (zero_le_one.trans hC1)]
    exact (le_max_right _ _).trans hC.le)
  let A := S-u
  let H₀ := 1/(1-μ)+ε*A
  have hA : 0 < A := sub_pos.mpr hu.2
  have hH₀ : 0 < H₀ := by dsimp [H₀]; positivity
  have hAH : H₀ ≤ H := by
    have hu0 : 0 ≤ u := hs.1.trans hu.1
    have hAT : A ≤ T := by dsimp [A]; linarith only [hS.2,hu0]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hAT hε.le) _
  have hstart' : 8*w*H₀ ≤ r*P*Real.sqrt C := by
    have hH' : 8*w*H ≤ Real.sqrt C*(r*P) :=
      (div_le_iff₀ (mul_pos hr hP)).1 ((le_max_left _ _).trans hMR)
    exact (mul_le_mul_of_nonneg_left hAH (by positivity)).trans (by simpa only [mul_comm] using hH')
  have hZS : ContinuousOn Z (Icc s S) := fun t ht => ((hZ t
    ⟨hs.1.trans ht.1,ht.2.trans_lt hS.2⟩).mono
      (show Icc s S ⊆ Ico 0 T from fun _ hv => ⟨hs.1.trans hv.1,hv.2.trans_lt hS.2⟩)).continuousWithinAt
  have hctrl := (proper_cone_sup_controls hμ.le hμ1.le hS.1 hZS).2
  have hz : Z u (k+1) < 0 := neg_pos.mp
    (pos_of_mul_pos_right (zero_lt_one.trans_le h1) (sub_nonneg.mpr hu.2.le))
  have hburst := proper_cone_entropy_burst k hμ hμ1 hZ hs.1 hu hS.2.le hctrl
    (by simpa [abs_of_neg hz,one_div] using hsmall)
    (by simpa [mul_pow, Nat.add_assoc] using hbig) hC1 hc hc2 hε hr hw hcP hcRP hstart'
  have hlog : J ≤ 1+8*c*Real.sqrt C/H₀ := by
    have h1' : J*H ≤ Real.sqrt C*(8*c) :=
      (div_le_iff₀ (by positivity : 0 < 8*c)).1 ((le_max_right _ _).trans hMR)
    have h2' := mul_le_mul_of_nonneg_left hAH hJ.le
    have h3' : J ≤ 8*c*Real.sqrt C/H₀ := (le_div_iff₀ hH₀).2
      (by nlinarith only [h1',h2'])
    linarith
  have hlog' := mul_le_mul_of_nonneg_left (Real.log_le_log hJ hlog) hQ.le
  have he : Q*Real.log J = G+1 := by dsimp [J]; rw [Real.log_exp]; field_simp
  rw [he] at hlog'
  have hG : G < Q*Real.log (1+8*c*Real.sqrt C/H₀) := by linarith only [hlog']
  exact ⟨S,hS,u,hu,k,by omega,((le_max_right _ _).trans (le_max_left _ _)).trans_lt hC,
    by simpa [Nat.add_assoc] using hmax,hn,hp,hG.trans_le hburst⟩


/-- The effective signed seed debt before a hypothetical remote peak
and intrinsic entropy expenditure after it refer to the same adjacent
shells of one fixed trajectory. -/
theorem nonextendible_remote_exact_max_seed_debt_and_entropy {μ T s ε r w : ℝ}
    (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ Ico 0 T) {Z : ℝ → L2}
    (hZ : IsPreterminalSolution μ T Z)
    (hNo : ¬ ∃ U > T, ∃ W : ℝ → L2, EqOn W Z (Ico 0 T) ∧
      ∀ t ∈ Icc 0 U, HasDerivWithinAt W (F μ (W t)) (Icc 0 U) t)
    (hε : 0 < ε) (hr : 0 < r) (hw : 0 < w) (N : ℕ) (L K G M : ℝ) :
    let c := min (1/2) (min (Real.sqrt (1-μ)/16) (r*Real.sqrt (1-μ)/(64*w)))
    ∃ S ∈ Ioo s T, ∃ u ∈ Ico s S, ∃ k ≥ N,
      let C := properConeSup μ s S Z
      L < C ∧ properConeTail μ S Z u (k+2) = C ∧
      K < (∫ t in u-(S-u)..u, negPart (Z t) (k+1)) ∧
      K < (∫ t in u..u+(S-u)/2, shellPos (Z t) (k+1)) ∧
      (G < ∫ t in u..u+c*(S-u)/Real.sqrt C, upstreamEntropyDensity r w ε k (Z t)) ∧
      ∀ a ∈ Icc 0 s, M + Real.log C/2 - Real.log (S-u) ≤
        ∫ t in a..u, effectiveSuffixDose μ Z (k+1) t := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    (eventually_proper_cone_peak_compact_effective_seed_debt (M := M) hμ hμ1.le hZ hs.2)
  obtain ⟨S,hS,u,hu,k,hk,hC,hmax,hn,hp,hG⟩ :=
    nonextendible_remote_exact_max_entropy_burst hμ hμ1 hs hZ hNo hε hr hw (max N J) (max 0 L) K G
  refine ⟨S,hS,u,hu,k,(le_max_left _ _).trans hk,(le_max_right _ _).trans_lt hC,
    hmax,hn,hp,hG,?_⟩
  intro a ha
  rw [←hmax]
  exact hJ (k+1) ((le_max_right _ _).trans (hk.trans (Nat.le_succ _)))
    ha (ha.2.trans hu.1) (hu.2.trans hS.2) hu.2
    (hmax.symm ▸ (le_max_left _ _).trans_lt hC)

end Obukhov
