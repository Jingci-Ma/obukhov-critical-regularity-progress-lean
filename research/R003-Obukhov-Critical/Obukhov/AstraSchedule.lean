import Obukhov.AstraHits

open Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Obukhov.Astra

structure Windows (T B C K : ℝ) (Z : ℝ → L2) (h s : ℕ → ℝ) (N : ℕ) : Prop where
  low : ∀ j ≥ N, Hit T (X Z j) 1 (h j)
  high : ∀ j ≥ N, Hit T (X Z j) B (s j)
  left : ∀ j ≥ N, h j < s j
  right : ∀ j ≥ N, s j < h (j+1)
  near : ∀ j ≥ N, (T-h j)*C < 1
  dose : ∀ j ≥ N, K < ∫ t in h j..h (j+1), X Z j t

variable {μ T B C K : ℝ} {Z : ℝ → L2} {h s : ℕ → ℝ} {N : ℕ}

theorem Windows.hstep (W : Windows T B C K Z h s N) (j : ℕ) (hj : N ≤ j) :
    h j < h (j+1) := (W.left j hj).trans (W.right j hj)

theorem Windows.sstep (W : Windows T B C K Z h s N) (j : ℕ) (hj : N ≤ j) :
    s j < s (j+1) := (W.right j hj).trans (W.left _ (by omega))

theorem Windows.advance (W : Windows T B C K Z h s N)
    {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k) : h j ≤ h k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact ih.trans (W.hstep _ (hj.trans hi)).le

theorem Windows.cold (W : Windows T B C K Z h s N)
    (hμ : 0 ≤ μ) (hZ : IsPreterminalSolution μ T Z)
    {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k) {t : ℝ} (ht : t ∈ Icc 0 (h j)) :
    0 < X Z k t ∧ X Z k t ≤ 1 := by
  have hh := W.low k (hj.trans hjk)
  have htk := ht.2.trans (W.advance hj hjk)
  exact ⟨backward_pos hμ hZ ht.1 htk hh.time.2 k (hh.eqn.symm ▸ zero_lt_one),
    hh.cap _ ⟨ht.1,htk⟩⟩

theorem Windows.pred (W : Windows T B C K Z h s N)
    (hμ : 0 < μ) (hZ : IsPreterminalSolution μ T Z) (hB : 0 < B)
    {j : ℕ} (hj : N ≤ j+1) : 0 < X Z j (s (j+1)) :=
  (W.high _ hj).predecessor hμ hZ hB
    (W.cold hμ.le hZ (show N ≤ j+2 by omega) le_rfl
      ⟨(W.high _ hj).time.1.le,(W.right _ hj).le⟩).1

/-- Given fixed proper compact tails and eventual unit exceedance, construct
the entire sequence on one trajectory. No terminal uniformity is an input. -/
theorem make_windows (hμ : 0 ≤ μ) (hT : 0 < T) (hZ : IsPreterminalSolution μ T Z)
    (hB : 1 < B) (hC : 0 < C) (hK : 0 ≤ K) (hBK : T*B ≤ K)
    (hco : ∀ᶠ j : ℕ in atTop, ∃ t ∈ Ico 0 T, 1 < X Z j t)
    (hcompact : ∀ a ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j : ℕ in atTop, ∀ t ∈ Icc 0 a, X Z j t < ε) :
    ∃ N h s, Windows T B C K Z h s N := by
  let a := max 0 (T - 1/(2*C))
  have ha : a ∈ Ico 0 T := ⟨le_max_left _ _,max_lt hT (sub_lt_self _ (by positivity))⟩
  have hnear : (T-a)*C < 1 := by
    have hb : T-a ≤ 1/(2*C) := by
      dsimp [a]
      linarith only [le_max_right (0:ℝ) (T-1/(2*C))]
    calc
      _ ≤ 1/(2*C)*C := mul_le_mul_of_nonneg_right hb hC.le
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  have hexp := Real.exp_pos (T+K)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hco.and (hcompact a ha 1 zero_lt_one)).and
    (hcompact a ha (1/Real.exp (T+K)) (by positivity)))
  have he (j : ℕ) : ∃ r : ℝ, N ≤ j → Hit T (X Z j) 1 r ∧ a < r := by
    by_cases hj : N ≤ j
    · obtain ⟨u,hu,hgt⟩ := (hN j hj).1.1
      have hcut := (hN j hj).1.2
      obtain ⟨r,hr,hr1,hpr⟩ := first hu.1 (X_cont hZ le_rfl hu.2 j)
        (hcut 0 (left_mem_Icc.mpr ha.1)) hgt
      refine ⟨r,fun _ => ⟨⟨⟨hr.1,hr.2.trans hu.2⟩,hr1,hpr⟩,?_⟩⟩
      exact lt_of_not_ge fun h => (hcut r ⟨hr.1.le,h⟩).ne hr1
    · exact ⟨0,fun h => (hj h).elim⟩
  choose h hh using he
  have low (j : ℕ) (hj : N ≤ j) := (hh j hj).1
  have hsmall (j : ℕ) (hj : N ≤ j) : X Z j 0 * Real.exp (T+K) < 1 :=
    (lt_div_iff₀ hexp).1 ((hN j hj).2 0 (left_mem_Icc.mpr ha.1))
  have hpos (j : ℕ) (hj : N ≤ j) : 0 < X Z j 0 :=
    backward_pos hμ hZ le_rfl (low j hj).time.1.le (low j hj).time.2 j
      (by rw [(low j hj).eqn]; exact zero_lt_one)
  have ho (j : ℕ) (hj : N ≤ j) : h j < h (j+1) := by
    have hn : N ≤ j+1 := by omega
    exact ordered hμ hZ (low j hj) (low _ hn) (hpos _ hn)
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right hK))
        (hpos _ hn).le).trans_lt (hsmall _ hn))
  have hd (j : ℕ) (hj : N ≤ j) : K < ∫ t in h j..h (j+1), X Z j t := by
    have hn : N ≤ j+1 := by omega
    exact long_dose hμ hZ (low j hj) (low _ hn) (ho j hj) (hpos _ hn) (hsmall _ hn)
  have he' (j : ℕ) : ∃ r, N ≤ j → Hit T (X Z j) B r ∧ h j < r ∧ r < h (j+1) := by
    by_cases hj : N ≤ j
    · obtain ⟨r,hr⟩ := high_hit hZ (low j hj) (low _ (by omega)) (ho j hj) hB (hBK.trans_lt (hd j hj))
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose s hs using he'
  exact ⟨N,h,s,low,fun j hj => (hs j hj).1,fun j hj => (hs j hj).2.1,
    fun j hj => (hs j hj).2.2,fun j hj =>
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (hh j hj).2.le T) hC.le).trans_lt hnear,hd⟩

end Obukhov.Astra
