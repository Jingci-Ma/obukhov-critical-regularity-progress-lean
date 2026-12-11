import Obukhov.TerminalTrace
import Obukhov.FrozenAheadFlux
import Obukhov.RelativePhysicalEnergy

/-! The terminal defect is precisely the limiting cumulative signed flux
through increasingly remote shells. The inner limits are proper-time limits,
so the definition requires no critical endpoint datum. -/
open Filter Set MeasureTheory
open scoped BigOperators Topology
noncomputable section
namespace Obukhov

private def physicalPrefix (μ : ℝ) (m : ℕ) (z : L2) : ℝ :=
  ∑ k ∈ Finset.range (m+1), μ^k * (z k)^2

private lemma physicalPrefix_add_tail {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (m : ℕ) (z : L2) :
    physicalPrefix μ m z + μ^(m+1)*frozenTailEnergy μ (m+1) z =
      physicalSq μ hμ0 hμ1 z := by
  let f (k : ℕ) := μ^k*(z k)^2
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ => by dsimp [f]; positivity)
    (fun k => mul_le_of_le_one_left (sq_nonneg (z k)) (pow_le_one₀ hμ0 hμ1)) (summable_sq z)
  rw [physicalSq_eq_tsum]
  change physicalPrefix μ m z + μ^(m+1)*frozenTailEnergy μ (m+1) z = ∑' k, f k
  rw [← hf.sum_add_tsum_nat_add (m+1)]
  apply congrArg (physicalPrefix μ m z + ·)
  unfold frozenTailEnergy
  rw [← tsum_mul_left]
  congr 1
  funext k
  dsimp [f]
  simp only [Nat.add_comm k (m+1), pow_add]
  ring

private lemma proper_weighted_prefix_flux {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {s : ℝ} (hs : s ∈ Ico 0 T)
    (m : ℕ) :
    μ^(m+1)*(∫ t in 0..s, -2*(Z t m*(Z t (m+1))^2)) =
      physicalPrefix μ m (Z 0) - physicalPrefix μ m (Z s) := by
  have h :=
    frozenTailEnergy_sub_eq_integral hμ0 hμ1 hZ (u := 0) le_rfl hs.1 hs.2 m
  have hP := physicalPrefix_add_tail hμ0 hμ1 m (Z 0)
  have hS := physicalPrefix_add_tail hμ0 hμ1 m (Z s)
  have hE : physicalSq μ hμ0 hμ1 (Z s) = physicalSq μ hμ0 hμ1 (Z 0) := by
    simp only [physicalSq_eq_tsum, ← terminalPhysicalScale_sq hμ0 hμ1,
      terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ hs]
  rw [← h, mul_sub]
  linarith

/-- If (W) is the scaled coordinate trace, proper outward flux across shell
(m) converges as time tends to (T), to the difference of two finite
physical prefixes. -/
theorem terminal_flux_eq_prefix_defect {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) (m : ℕ) :
    Tendsto (fun s => μ^(m+1)*(∫ t in 0..s, -2*(Z t m*(Z t (m+1))^2)))
      (𝓝[Ico 0 T] T)
      (𝓝 (physicalPrefix μ m (Z 0) - ∑ k ∈ Finset.range (m+1), (W k)^2)) := by
  have hp (t : ℝ) (k : ℕ) : (terminalPhysicalScale μ hμ1 (Z t) k)^2 =
      μ^k * (Z t k)^2 := by
    rw [terminalPhysicalScale_apply, mul_pow, ←pow_mul, Nat.mul_comm k 2,
      pow_mul, Real.sq_sqrt hμ0]
  have hsum : Tendsto (fun s => physicalPrefix μ m (Z s)) (𝓝[Ico 0 T] T)
      (𝓝 (∑ k ∈ Finset.range (m+1), (W k)^2)) := by
    simpa only [physicalPrefix, hp] using
      (tendsto_finset_sum _ (fun k _ => (hW k).pow 2))
  refine ((tendsto_const_nhds (x := physicalPrefix μ m (Z 0))).sub hsum).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)] with s hs
  exact (proper_weighted_prefix_flux hμ0 hμ1 hZ hs m).symm

/-- The limiting terminal fluxes through the far shells converge to the
physical energy defect, without any hypothesis on the sign of the shells. -/
theorem terminal_flux_recovers_physical_defect {μ T : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) :
    ∃ flux : ℕ → ℝ,
      (∀ m, Tendsto (fun s => μ^(m+1)*(∫ t in 0..s, -2*(Z t m*(Z t (m+1))^2)))
        (𝓝[Ico 0 T] T) (𝓝 (flux m))) ∧
      Tendsto flux atTop (𝓝 (‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 - ‖W‖^2)) := by
  refine ⟨fun m => physicalPrefix μ m (Z 0) - ∑ k ∈ Finset.range (m+1), (W k)^2,
    terminal_flux_eq_prefix_defect hμ0.le hμ1 hZ hW, ?_⟩
  have hP : Tendsto (fun m => physicalPrefix μ m (Z 0)) atTop
      (𝓝 (‖terminalPhysicalScale μ hμ1 (Z 0)‖^2)) := by
    rw [terminalPhysicalScale_sq hμ0.le hμ1]
    have hf : Summable fun k : ℕ => μ^k*(Z 0 k)^2 :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun k => mul_le_of_le_one_left (sq_nonneg (Z 0 k)) (pow_le_one₀ hμ0.le hμ1))
        (summable_sq (Z 0))
    exact hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hQ : Tendsto (fun m => ∑ k ∈ Finset.range (m+1), (W k)^2) atTop (𝓝 (‖W‖^2)) := by
    rw [norm_sq_eq_tsum]
    exact (summable_sq W).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact hP.sub hQ


/-- The scaled tail energy has a terminal limit; it splits into the
missing energy and the terminal trace tail. -/
theorem terminal_physical_tail_limit {μ T : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {Z : ℝ → L2} (hZ : IsPreterminalSolution μ T Z) {W : L2}
    (hW : ∀ k, Tendsto (fun t => terminalPhysicalScale μ hμ1 (Z t) k)
      (𝓝[Ico 0 T] T) (𝓝 (W k))) (m : ℕ) :
    Tendsto (fun t => μ^(m+1)*frozenTailEnergy μ (m+1) (Z t))
      (𝓝[Ico 0 T] T)
      (𝓝 (‖terminalPhysicalScale μ hμ1 (Z 0)‖^2 -
        ∑ k ∈ Finset.range (m+1), (W k)^2)) := by
  have hp (t : ℝ) (k : ℕ) : (terminalPhysicalScale μ hμ1 (Z t) k)^2 =
      μ^k * (Z t k)^2 := by
    rw [terminalPhysicalScale_apply, mul_pow, ←pow_mul, Nat.mul_comm k 2,
      pow_mul, Real.sq_sqrt hμ0]
  have hsum : Tendsto (fun s => physicalPrefix μ m (Z s)) (𝓝[Ico 0 T] T)
      (𝓝 (∑ k ∈ Finset.range (m+1), (W k)^2)) := by
    simpa only [physicalPrefix, hp] using
      (tendsto_finset_sum _ (fun k _ => (hW k).pow 2))
  refine ((tendsto_const_nhds (x := ‖terminalPhysicalScale μ hμ1 (Z 0)‖^2)).sub hsum).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := T) (s := Ico 0 T)] with t ht
  have he := physicalPrefix_add_tail hμ0 hμ1 m (Z t)
  rw [physicalSq_eq_tsum, ← terminalPhysicalScale_sq hμ0 hμ1,
    terminalPhysicalScale_norm_conserved hμ0 hμ1 hZ ht] at he
  linarith

end Obukhov
