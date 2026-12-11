import Obukhov.AstraRecord
import Obukhov.AstraSchedule

open Filter Set MeasureTheory
open scoped Topology Real Interval
noncomputable section
namespace Obukhov.Astra

variable {μ T B C K : ℝ} {Z : ℝ → L2} {h s : ℕ → ℝ} {N : ℕ}

def CompactTail (T : ℝ) (Z : ℝ → L2) : Prop :=
  ∀ a ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ t ∈ Icc 0 a, X Z j t < ε

def Records (T : ℝ) (Z : ℝ → L2) : Prop :=
  ∀ L : ℕ, ∀ A : ℝ, ∃ j ≥ L, ∃ r ∈ Ico 0 T, A < X Z j r ∧
    ∀ i : ℕ, ∀ t ∈ Icc 0 r, X Z i t ≤ X Z j r

theorem make_records (hZ : IsPreterminalSolution μ T Z)
    (hcompact : CompactTail T Z)
    (hpre : ∀ L : ℕ, ∃ D : ℝ, ∀ j < L, ∀ t ∈ Ico 0 T, X Z j t ≤ D)
    (hbig : ∀ A : ℝ, ∃ i, ∃ t ∈ Ico 0 T, A < X Z i t) : Records T Z := by
  intro L A
  obtain ⟨D,hD⟩ := hpre L
  obtain ⟨i,t,ht,hgt⟩ := hbig (max 1 (max A D))
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hcompact t ht 1 zero_lt_one)
  have htmax (j : ℕ) : ∃ r ∈ Icc 0 t, IsMaxOn (X Z j) (Icc 0 t) r :=
    isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr ht.1⟩ (X_cont hZ le_rfl ht.2 j)
  choose r hr hr' using htmax
  let n := max P (i+1)
  have hi : i ∈ Finset.range n := Finset.mem_range.mpr ((Nat.lt_succ_self i).trans_le
    (le_max_right _ _))
  obtain ⟨j,hj,hmax⟩ := (Finset.range n).exists_max_image (fun j => X Z j (r j)) ⟨i,hi⟩
  have hmain := hgt.trans_le ((hr' i (right_mem_Icc.mpr ht.1)).trans (hmax i hi))
  have hjt : r j ∈ Ico 0 T := ⟨(hr j).1,(hr j).2.trans_lt ht.2⟩
  have hlarge := (max_lt_iff.mp (max_lt_iff.mp hmain).2)
  refine ⟨j,le_of_not_gt (fun h => hlarge.2.not_ge (hD j h _ hjt)),r j,hjt,hlarge.1,?_⟩
  intro l u hu
  have hut : u ∈ Icc 0 t := ⟨hu.1,hu.2.trans (hr j).2⟩
  rcases lt_or_ge l n with hl | hl
  · exact (hr' l hut).trans (hmax l (Finset.mem_range.mpr hl))
  · exact (hP l ((le_max_left _ _).trans hl) u hut).le.trans (max_lt_iff.mp hmain).1.le

private theorem initial_block {μ M z w a b : ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ 1)
    (hz : z ∈ Icc 0 M) (hw : w ∈ Icc 0 M) (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    (-z)^2+μ*(-w)^2+μ^2*a^2+μ^3*b^2 ≤ 4*M^2 := by
  have aux (x : ℝ) (hx : x ∈ Icc 0 M) (n : ℕ) : μ^n*x^2 ≤ M^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ hμ hm) (sq_nonneg x)).trans
      ((one_mul _).le.trans (pow_le_pow_left₀ hx.1 hx.2 2))
  have hw' := aux w hw 1
  rw [pow_one] at hw'
  rw [neg_sq,neg_sq]
  linarith only [pow_le_pow_left₀ hz.1 hz.2 2,hw',aux a ha 2,aux b hb 3]

/-- A preceding sign change and a running record supply a two-shell cap. -/
theorem older_cap (hμ : 0 < μ) (hm : μ ≤ 1) (hZ : IsPreterminalSolution μ T Z)
    {k : ℕ} {p r M : ℝ} (hp : 0 ≤ p) (hr : r < T) (hM : 0 < M)
    (hl : X Z k p ≤ 0) (hz : 0 ≤ X Z (k+1) p) (hw : 0 ≤ X Z (k+2) p)
    (ha : 0 ≤ X Z (k+3) p) (hb : 0 < X Z (k+4) r)
    (hbound : ∀ i : ℕ, ∀ t ∈ Icc 0 r, X Z i t ≤ M) :
    ∀ t ∈ Icc p r, -X Z (k+1) t ≤ (2/√μ)*M ∧ -X Z (k+2) t ≤ (2/√μ)*M := by
  let z := fun t => -X Z (k+1) t
  let w := fun t => -X Z (k+2) t
  let a := X Z (k+3)
  let b := X Z (k+4)
  let D := fun t => 2*X Z k t*(z t)^2-2*μ^4*b t*(X Z (k+5) t)^2
  have hc := X_cont hZ hp hr
  have he : ContinuousOn (block μ z w a b) (Icc p r) :=
    ((((hc (k+1)).neg.pow 2).add (continuousOn_const.mul ((hc (k+2)).neg.pow 2))).add
      (continuousOn_const.mul ((hc (k+3)).pow 2))).add
      (continuousOn_const.mul ((hc (k+4)).pow 2))
  have hd (t : ℝ) (ht : t ∈ Ioo p r) : HasDerivAt (block μ z w a b) (D t) t := by
    have ht' : t ∈ Ioo 0 T := ⟨hp.trans_lt ht.1,ht.2.trans hr⟩
    apply block_derivative (l := X Z k t) (v := X Z (k+5) t)
    · convert (X_der hZ ht' k).neg using 1
      dsimp [z,w]
      ring
    · convert (X_der hZ ht' (k+1)).neg using 1
      dsimp [w,z,a]
      ring
    · simpa only [w,a,b,neg_neg] using X_der hZ ht' (k+2)
    · exact X_der hZ ht' (k+3)
  have hn (t : ℝ) (ht : t ∈ Ioo p r) : D t ≤ 0 := by
    have h0 := forward_nonpos hμ.le hZ hp ht.1.le (ht.2.trans hr) k hl
    have h1 : 0 < b t := backward_pos hμ.le hZ (hp.trans ht.1.le) ht.2.le hr _ hb
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h0) (sq_nonneg _)).trans (by positivity))
  intro t ht
  have hp' : p ∈ Icc 0 r := ⟨hp,ht.1.trans ht.2⟩
  have hi : block μ z w a b p ≤ 4*M^2 := initial_block hμ.le hm
    ⟨hz,hbound _ _ hp'⟩ ⟨hw,hbound _ _ hp'⟩ ⟨ha,hbound _ _ hp'⟩
    ⟨(backward_pos hμ.le hZ hp hp'.2 hr _ hb).le,hbound _ _ hp'⟩
  exact block_cap hμ hm hM (((anti he hd hn) (left_mem_Icc.mpr hp'.2) ht ht.1).trans hi)

end Obukhov.Astra
