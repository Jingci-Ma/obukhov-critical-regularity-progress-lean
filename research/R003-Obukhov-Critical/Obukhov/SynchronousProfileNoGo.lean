import Obukhov.Exposure

open Set Filter
open scoped Topology
namespace Obukhov

/-- A nonnegative bounded monotone scale-synchronous profile cannot rise from
zero to one under the indicated functional differential equation. This does
not impose or prove any such profile hypothesis for actual shell solutions. -/
theorem no_monotone_synchronous_profile {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hbound : ∀ x ≥ 0, f x ≤ 1) (hzero : f 0 = 0)
    (hc0 : ContinuousWithinAt f (Ici 0) 0)
    (hlim : Tendsto f atTop (𝓝 1))
    (hd : ∀ x > 0, HasDerivAt f (q*(f (x/q)^2-f (q*x)*f x)) x) : False := by
  let r := Real.sqrt q
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrq : r^2 = q := Real.sq_sqrt hq.le
  have hr1 : r < 1 := by nlinarith
  let d := 1/r
  have hd1 : 1 < d := (lt_div_iff₀ hr).2 (by simpa using hr1)
  have hqd : q*d^2 = 1 := by
    dsimp [d]
    field_simp [hr.ne']
    nlinarith [hrq]
  have he : ∀ᶠ x in atTop, (1/2:ℝ) ≤ f x :=
    (hlim.eventually (Ioi_mem_nhds (show (1/2:ℝ)<1 by norm_num))).mono fun _ hx => le_of_lt hx
  obtain ⟨H,hH⟩ := eventually_atTop.1 he
  let S := max H (1/(q/2*(d-1)))
  have hk0 : 0 < q/2*(d-1) := mul_pos (by positivity) (sub_pos.mpr hd1)
  have hS : 0 < S := (one_div_pos.mpr hk0).trans_le (le_max_right _ _)
  have hK : 1 ≤ (q/2)*(S*(d-1)) := by
    have hh := (div_le_iff₀ hk0).1 (le_max_right H (1/(q/2*(d-1))))
    nlinarith only [hh]
  let x := fun n : ℕ => S*d^n
  have hx0 : x 0 = S := by simp [x]
  have hxS (n : ℕ) : S ≤ x n := by
    simpa [x] using mul_le_mul_of_nonneg_left (one_le_pow₀ hd1.le (n := n)) hS.le
  have hxp (n : ℕ) : 0 < x n := hS.trans_le (hxS n)
  have hxsucc (n : ℕ) : x (n+1) = x n*d := by simp [x, pow_succ, mul_assoc]
  have hxstep (n : ℕ) : x n < x (n+1) := by
    rw [hxsucc]
    nlinarith only [mul_pos (hxp n) (sub_pos.mpr hd1)]
  have hxgap (n : ℕ) : S*(d-1) ≤ x (n+1)-x n := by
    rw [hxsucc]
    nlinarith only [mul_le_mul_of_nonneg_right (hxS n) (sub_nonneg.mpr hd1.le)]
  have hqshift (n : ℕ) : q*x (n+2) = x n := by
    rw [show n+2 = n+1+1 by omega, hxsucc, hxsucc]
    calc
      q*(x n*d*d) = x n*(q*d^2) := by ring
      _ = x n := by rw [hqd, mul_one]
  have hhalf (u : ℝ) (hu : S ≤ u) : (1/2:ℝ) ≤ f u :=
    hH u ((le_max_left _ _).trans hu)
  have hderlower (n : ℕ) (u : ℝ) (hu : u ∈ Ioo (x (n+1)) (x (n+2))) :
      (q/2)*(f (x (n+1))-f (x n)) ≤ q*(f (u/q)^2-f (q*u)*f u) := by
    have hup : 0 < u := (hxp _).trans hu.1
    have hleft := hf (hxp (n+1)).le hup.le hu.1.le
    have hright : f (q*u) ≤ f (x n) := by
      apply hf (mul_nonneg hq.le hup.le) (hxp n).le
      rw [← hqshift n]
      exact mul_le_mul_of_nonneg_left hu.2.le hq.le
    have hdiv : u ≤ u/q := by
      apply (le_div_iff₀ hq).2
      nlinarith only [mul_nonneg hup.le (sub_nonneg.mpr hq1.le)]
    have hfdiv := hf hup.le (hup.le.trans hdiv) hdiv
    have hfu := hhalf u ((hxS (n+1)).trans hu.1.le)
    have hg : 0 ≤ f (x (n+1)) - f (x n) := sub_nonneg.mpr
      (hf (hxp n).le (hxp (n+1)).le (hxstep n).le)
    have hf0 : 0 ≤ f u := by linarith
    have hsq := pow_le_pow_left₀ hf0 hfdiv 2
    have hm : (1/2)*(f (x (n+1))-f (x n)) ≤ f (u/q)^2-f (q*u)*f u := by
      have hdiff : f (x (n+1))-f (x n) ≤ f u-f (q*u) := by linarith
      nlinarith only [hsq, mul_le_mul_of_nonneg_left hdiff hf0,
        mul_le_mul_of_nonneg_right hfu hg]
    calc
      _ = q*((1/2)*(f (x (n+1))-f (x n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hq.le
  let g := fun n => f (x (n+1))-f (x n)
  have hgrec (n : ℕ) : g n ≤ g (n+1) := by
    obtain ⟨u,hu,hm⟩ := exists_hasDerivAt_eq_slope f
      (fun u => q*(f (u/q)^2-f (q*u)*f u)) (hxstep (n+1))
      (fun u hu => (hd u ((hxp _).trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hd u ((hxp _).trans hu.1))
    have hL := hderlower n u hu
    rw [hm] at hL
    have hL' := (le_div_iff₀ (sub_pos.mpr (hxstep (n+1)))).1 hL
    have hG : 0 ≤ g n := sub_nonneg.mpr (hf (hxp n).le (hxp (n+1)).le (hxstep n).le)
    have hgl := mul_le_mul_of_nonneg_right hK hG
    have hgr := mul_le_mul_of_nonneg_left (hxgap (n+1))
      (mul_nonneg (show 0 ≤ q/2 from by positivity) hG)
    change g n ≤ f (x (n+1+1))-f (x (n+1))
    change (q/2*g n)*(x (n+1+1)-x (n+1)) ≤ _ at hL'
    nlinarith only [hL', hgl, hgr]
  have hgn (n : ℕ) : 0 ≤ g n := sub_nonneg.mpr
    (hf (hxp n).le (hxp (n+1)).le (hxstep n).le)
  have hgz (n : ℕ) : g n = 0 := by
    by_contra hn
    have hpos : 0 < g n := lt_of_le_of_ne (hgn n) (Ne.symm hn)
    have hmonog : Monotone g := monotone_nat_of_le_succ hgrec
    have hsum (m : ℕ) : (m:ℝ)*g n ≤ f (x (n+m))-f (x n) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hh : g n ≤ g (n+m) := hmonog (Nat.le_add_right n m)
        change g n ≤ f (x (n+m+1))-f (x (n+m)) at hh
        rw [Nat.cast_succ, Nat.add_succ]
        nlinarith only [ih,hh]
    obtain ⟨m,hm⟩ := exists_nat_gt ((1-f (x n))/g n)
    have hlarge := (div_lt_iff₀ hpos).1 hm
    linarith only [hlarge, hsum m, hbound (x (n+m)) (hxp (n+m)).le]
  have hconstant (n : ℕ) : f (x n) = f S := by
    induction n with
    | zero => rw [hx0]
    | succ n ih =>
      have hh := hgz n
      change f (x (n+1))-f (x n)=0 at hh
      linarith only [hh, ih]
  have hxtop : Tendsto x atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hd1).const_mul_atTop hS
  have hSone : f S = 1 := by
    have heq : f ∘ x = fun _ : ℕ => f S := funext hconstant
    have h := hlim.comp hxtop
    rw [heq] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  let p := (q+1)/2
  have hpq : q < p := by dsimp [p]; linarith
  have hp0 : 0 < p := hq.trans hpq
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hback (R : ℝ) (hR : 0 < R) (hFR : f R = 1) : f (p*R) = 1 := by
    let u := p*R/q
    have hu : R < u := (lt_div_iff₀ hq).2 (by nlinarith only [mul_pos hR (sub_pos.mpr hpq)])
    have hup := hR.trans hu
    have hflat (z : ℝ) (hz : R ≤ z) : f z = 1 := by
      have hh := hf hR.le (hR.le.trans hz) hz
      linarith only [hh, hFR, hbound z (hR.le.trans hz)]
    have he : ∀ᶠ z in 𝓝 u, R < z := Ioi_mem_nhds hu
    have heq : f =ᶠ[𝓝 u] fun _ : ℝ => (1:ℝ) :=
      he.mono fun z hz => hflat z hz.le
    have hz := ((hasDerivAt_const u (1:ℝ)).congr_of_eventuallyEq heq).unique (hd u hup)
    have huq : u ≤ u/q := (le_div_iff₀ hq).2
      (by nlinarith only [mul_nonneg hup.le (sub_nonneg.mpr hq1.le)])
    rw [hflat u hu.le, hflat (u/q) (hu.le.trans huq)] at hz
    have hqu : q*u=p*R := by
      dsimp [u]
      field_simp [hq.ne']
    rw [hqu] at hz
    have hh : 1 ^ 2 - f (p*R)*1 = 0 :=
      (mul_eq_zero.mp hz.symm).resolve_left hq.ne'
    linarith
  have hseq (n : ℕ) : f (p^n*S) = 1 := by
    induction n with
    | zero => simpa using hSone
    | succ n ih =>
      rw [pow_succ, show p^n*p*S = p*(p^n*S) by ring]
      exact hback _ (mul_pos (pow_pos hp0 _) hS) ih
  have hlt : Tendsto (fun n : ℕ => p^n*S) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).mul_const S
  have hmem : ∀ᶠ n : ℕ in atTop, p^n*S ∈ Ici (0:ℝ) :=
    Eventually.of_forall fun n => mul_nonneg (pow_nonneg hp0.le n) hS.le
  have hfc : Tendsto f (𝓝[Ici 0] 0) (𝓝 (f 0)) := hc0
  have hfinal := hfc.comp (tendsto_nhdsWithin_iff.2 ⟨hlt,hmem⟩)
  rw [show (f ∘ fun n : ℕ => p^n*S) = fun _ : ℕ => (1:ℝ) from funext hseq, hzero] at hfinal
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hfinal)

end Obukhov
