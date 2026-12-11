import Obukhov.UpstreamLogTerminal
import Obukhov.UpstreamYoung

open Set Filter
open scoped Topology
noncomputable section
namespace Obukhov
theorem upstreamYoungPrimitive_eq (ε x : ℝ) :
    upstreamYoungPrimitive ε x = upstreamLogPrimitive ε x := by
  simp only [upstreamYoungPrimitive,upstreamLogPrimitive,one_div]

/-- Interchange an increasing shell cutoff and an increasing time endpoint
when the proper-time infinite sum has a finite terminal limit. The
inequalities, not a dominating spacetime function, control the interchange. -/
theorem tendsto_terminal_monotone_cutoff {T B : ℝ} (hT : 0 < T)
    {R : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hAt : Tendsto f (𝓝[Ico 0 T] T) (𝓝 B))
    (hS : ∀ s ∈ Ico 0 T, Tendsto (fun n => R n s) atTop (𝓝 (f s)))
    (hN : ∀ n, Tendsto (R n) (𝓝[Ico 0 T] T) (𝓝 (R n T)))
    (hn : ∀ s ∈ Ico 0 T, Monotone (fun n => R n s))
    (ht : ∀ n, MonotoneOn (R n) (Icc 0 T)) :
    Tendsto (fun n => R n T) atTop (𝓝 B) := by
  haveI : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ico hT.ne]
    exact right_mem_Icc.mpr hT.le)
  have he : ∀ᶠ s in 𝓝[Ico 0 T] T, s ∈ Ico 0 T := eventually_mem_nhdsWithin
  have hdom (n : ℕ) (s : ℝ) (hs : s ∈ Ico 0 T) : R n s ≤ f s :=
    ge_of_tendsto (hS s hs) (eventually_atTop.2 ⟨n,fun _ hi => hn s hs hi⟩)
  have hub (n : ℕ) : R n T ≤ B :=
    le_of_tendsto_of_tendsto (hN n) hAt (he.mono (fun s hs => hdom n s hs))
  apply tendsto_order.2
  refine ⟨?_,fun _ hx => Eventually.of_forall (fun n => (hub n).trans_lt hx)⟩
  intro x hx
  have hx' : ∀ᶠ s in 𝓝[Ico 0 T] T, x < f s := (tendsto_order.1 hAt).1 x hx
  obtain ⟨s,hs,hxs⟩ := (he.and hx').exists
  exact ((tendsto_order.1 (hS s hs)).1 x hxs).mono fun n h =>
    h.trans_le (ht n (Ico_subset_Icc_self hs) ⟨hT.le,le_rfl⟩ hs.2.le)

/-- If finite positive boundary loads form the remainder in a convergent
cutoff balance, an individual load with positive coefficient must vanish. -/
theorem tendsto_boundary_load_zero {r : ℝ} (hr : 0 < r) {A B R F : ℕ → ℝ} {l : ℝ}
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, r*A n ≤ B n)
    (hBalance : ∀ n, R n + B n = F n)
    (hR : Tendsto R atTop (𝓝 l)) (hF : Tendsto F atTop (𝓝 l)) :
    Tendsto A atTop (𝓝 0) := by
  have hZ : Tendsto (fun n => (F n - R n)/r) atTop (𝓝 0) := by
    simpa using (hF.sub hR).div_const r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ
  · exact hA
  · intro n
    apply (le_div_iff₀ hr).2
    rw [show F n-R n = B n by linarith only [hBalance n],mul_comm]
    exact hB n

/-- Choose continuous scalar extensions of every coordinate simultaneously.
No critical-space trace is asserted. -/
theorem exists_continuous_terminal_extension {μ T : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) :
    ∃ U : ℝ → ℕ → ℝ, (∀ j, Continuous (fun t => U t j)) ∧
      (∀ t ∈ Ico 0 T, ∀ j, U t j = Z t j) := by
  have hExt (k : ℕ) : ∃ z : ℝ → ℝ, Continuous z ∧ EqOn (fun t => Z t k) z (Ico 0 T) := by
    obtain ⟨L,hL⟩ := terminalCoordinate_lipschitz hμ hμ1 hZ k
    obtain ⟨z,hz,hEq⟩ := hL.extend_real
    exact ⟨z,hz.continuous,hEq⟩
  choose z hz hEq using hExt
  exact ⟨fun t k => z k t,hz,fun t ht j => (hEq j ht).symm⟩

/-- Finite coordinate primitives respect the terminal evaluation under a
continuous extension; each coordinate in a cutoff is legitimate. -/
theorem upstream_young_potential_continuous {q w ε : ℝ} (hε : 0 < ε)
    {U : ℝ → ℕ → ℝ} (hU : ∀ j, Continuous (fun t => U t j)) (n : ℕ) :
    Continuous (fun t => upstreamYoungPotential q w ε n (U t)) := by
  unfold upstreamYoungPotential
  refine continuous_finset_sum _ (fun k _ => continuous_const.mul ?_)
  have hp : Continuous (upstreamYoungPrimitive ε) :=
    continuous_iff_continuousAt.2 (fun _ => (upstreamYoungPrimitive_hasDerivAt hε).continuousAt)
  exact hp.comp (hU (k+1))

/-- The cutoff potential converges for all closed times, even without a
critical-norm bound. -/
theorem upstream_young_potential_cutoff_tendsto {μ T q w ε : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT : 0 < T) (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z)
    {U : ℝ → ℕ → ℝ} (hU : ∀ j, Continuous (fun t => U t j))
    (hEq : ∀ t ∈ Ico 0 T, ∀ j, U t j = Z t j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => upstreamYoungPotential q w ε n (U t)) atTop
      (𝓝 ((∑' j : ℕ, q^j*upstreamLogPrimitive ε (U t (j+1)))/w)) := by
  have hsum := upstream_log_summable_of_geometric_bound (Real.sqrt_pos.mpr hμ)
    (by simpa using Real.sqrt_le_sqrt hμ1) hq0 hq1 hε
    (norm_nonneg (terminalPhysicalScale μ hμ1 (Z 0)))
    (closed_coordinate_geometric_bound hμ hμ1 hT hZ hU hEq ht)
  convert hsum.hasSum.tendsto_sum_nat.div_const w using 1
  funext n
  unfold upstreamYoungPotential
  rw [Finset.sum_div]
  congr 1
  funext j
  rw [upstreamYoungPrimitive_eq, div_mul_eq_mul_div]

end Obukhov
