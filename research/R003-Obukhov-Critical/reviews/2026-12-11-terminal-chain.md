# Review: terminal-trace chain on `research/R003-relative-terminal-tail-dot` (2026-12-11)

Reviewer: Claude (Opus 5.5), 2026-12-11, in the cloud container of the R003 thread.
Requested by Mark on 2026-12-11: "GPT and I have made a lot more progress; take a look and see what's still missing."

## Commits reviewed

- 35 commits in one linear chain on top of Stage 10 (`7cf6c7c19635b053038fe60603eaaacc7058090b`):
  `a74469d` (nonnegative-shell barrier) and `87e9fc1` (cubic valleys), both reviewed on 2026-12-10, then 32 new
  commits from `0bb9957` (exposure-quadratic) to `038f4cd` (relative terminal tail), then `6af7139`
  (restores `Obukhov/OlderPlateauEnergy.lean`). Each of the 34 `research/R003-*-dot` branches points at a commit of
  this chain. The tip is `research/R003-relative-terminal-tail-dot` at `6af7139`.
- Author field: Jingci Ma (written with GPT, per Mark).
- Content: about 132 new Lean files (140 `Obukhov` modules in total, 17 of them importing Mathlib directly),
  README +714 lines (appended, nothing deleted), `notes/ExposureWindows.md`, `notes/WeightedTailMoment.md`,
  `scripts/AuditAxioms.lean` (239 required names), `verification.json` and logs.
- No Lean file that existed at Stage 10 was changed. Between `7cf6c7c` and `6af7139`, the only modified files are
  `Obukhov.lean` (imports), `README.md` (appended), `scripts/AuditAxioms.lean` and `verification.json`.
- The chain does **not** contain Stage 11 (`f542bad`: `Obukhov/Tail.lean`, the numerics, README §15 and the
  2026-12-10 review).

## Verdict

- The chain holds. Built here with the pinned toolchain, it passes `lake --wfail build` and the full axiom audit,
  with only the standard axioms. The statements read below say what the README says, and their hypotheses are
  not vacuous.
- CI was red on 24 commits, `eb34b25` to `038f4cd`: `Obukhov/ColdRightNormalization.lean` (added in `eb34b25`)
  imports `Obukhov/OlderPlateauEnergy.lean`, which had not been committed. `6af7139` adds it, and CI is green there.
- The Kiselev–Zlatoš question is still open. The chain narrows a possible breakdown to a single scenario
  (see "What is still missing"), and nothing in it rules that scenario out.

## What was checked here (executed, not cited)

Pinned toolchain: Lean 4.24.0, Lake 5.0.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, built from source in
this container. `Mathlib.Analysis.Normed.Group.Tannery`, `Mathlib.Analysis.Real.Pi.Bounds`,
`Mathlib.Topology.UniformSpace.Dini` and their dependencies were added to the local Mathlib build.
Commands, from the project directory unless noted:
`lake --wfail build`, `lake env lean scripts/AuditAxioms.lean`, and from the repository root
`python3 scripts/verify.py --project research/R003-Obukhov-Critical --source-only`.
The condensed output is in `2026-12-11-terminal-chain.log` next to this file.

| Check | `038f4cd`, `ColdRightNormalization` import removed locally (139 of 140 modules) | `6af7139` (all 140 modules) |
|---|---|---|
| source scan | passed | passed |
| `lake --wfail build` | passed, 2682 jobs, no warnings | passed, 2684 jobs, no warnings |
| full axiom audit | passed for 1710 theorem declarations (15 min) | passed for 1734 theorem declarations (15 min), the same count as CI |
| GitHub Actions (cited, not run here) | failed on every push from `eb34b25` to `038f4cd`, for example runs 48619637575 and 48693860742: `no such file or directory … Obukhov/OlderPlateauEnergy.lean` | run 48697946904 success. R003 job: build 2684 jobs, audit passed for 1734 theorem declarations |

Integration test (build only). `6af7139` plus Stage 11's `Obukhov/Tail.lean` from `f542bad`, imported from the root
file, passes `lake --wfail build`: 2685 jobs, no warnings, no name clashes. The Stage 11 theorems were audited at
`f542bad`. A full audit of the combined tree was not run.

Each theorem in the table below appears in the audit output with `[propext, Classical.choice, Quot.sound]`.

## Mathematics

Independent starting point (reviewer, before reading the chain's proofs). Take Z' = F(Z) with
F(Z)_k = μZ_{k+1}² − Z_{k−1}Z_k and 0 < μ < 1.

- F is homogeneous of degree 2, so W(t) = −Z(c − t) is again a solution. Positive parts near the terminal time
  therefore play the role that negative parts play at the initial time.
- The tail T_j = Σ_{k≥j} μ^{k−j} Z_k² satisfies T_j' = −2Z_{j−1}Z_j² (Stage 11). Forward in time,
  T_j(t) ≤ T_j(0) exp(2∫(Z_{j−1})⁻). Backward from a later time v, T_j(u) ≤ T_j(v) exp(2∫_u^v (Z_{j−1})⁺).
- Each coordinate is Lipschitz on [0, T), because the physical energy E = Σ μ^k Z_k² is conserved.
  So a coordinatewise terminal trace v exists, and Fatou gives Σ μ^k v_k² ≤ E.

From these facts I expected the following. A bound on the positive part of the trace should give continuation,
through the backward estimate on a short window. Nothing, however, controls large positive values at remote
shells. The chain proves exactly this.

Statements read. Every hypothesis list contains 0 < μ, μ < 1 (or μ ≤ 1), T > 0 and `IsPreterminalSolution μ T Z`:
an ℓ²-valued solution on [0, T), differentiable within [0, T). Every continuation conclusion gives an ℓ² solution
on [0, S] with S > T that agrees with Z on [0, T).

| Theorem (file) | Content |
|---|---|
| `exists_terminal_coordinate_trace` (`TerminalTrace.lean`) | Every coordinate has a limit as t → T⁻. |
| `no_physical_terminal_defect` (`NoPhysicalDefect.lean`) | If the physically scaled vectors converge coordinatewise to W ∈ ℓ², then ‖W‖ equals the conserved physical norm: no energy is lost at T. |
| `extend_of_terminal_trace_no_defect` (`TerminalRelativeContinuation.lean`) | A trace z ∈ ℓ² carrying the full physical energy gives continuation. |
| `extend_of_bounded_terminal_trace` (`NoDefectTraceContinuation.lean`) | A bounded trace gives continuation. |
| `extend_of_bounded_positive_terminal_trace` (`PositiveAgeContinuation.lean`) | An upper bound on the positive parts of the trace alone gives continuation. |
| `extend_of_eventually_nonpositive_terminal_trace` (`PermanentNegativeSuffix.lean`) | A trace that is ≤ 0 on all remote shells gives continuation, with no bound on its size. |
| `terminal_trace_and_sign_flip_obstruction` (`PermanentNegativeSuffix.lean`) | Without continuation, the trace exists and is unbounded. For every s < T and every N, some shell j ≥ N has Z_j(s) < 0 < Z_j(t) for some t in (s, T). |
| `extend_of_typeI_negPart`, `exists_typeI_negPart_violation` (`TypeIExclusion.lean`), `exists_loglog_negPart_violation` (`LogLogExclusion.lean`) | At a breakdown, a Type-I bound on the negative parts fails, and so does the log-log bound when c·(−log √μ) < 1/2. |
| `extend_of_cofinal_terminal_return_budget`, `extend_of_cofinal_quiet_terminal_cuts`, `nonextendible_cold_terminal_cut_round_trip` (`TerminalReturnBudget.lean`) | A return budget, or quiet cuts, along cofinally many shells give continuation. Without continuation, each cold terminal cut is charged twice on disjoint intervals. |
| `cold_receiver_alone_does_not_bound_effective_excess` (`ColdBandCounterexample.lean`) | An explicit global two-shell solution. Coldness and angular concentration alone give no datum-independent bound. This limits a proof strategy, not the question. |

Vacuity check. In the return-budget theorems, the hypotheses `hW` (physical convergence to W) and `hN`
(‖W‖ equals the initial physical norm) hold for every preterminal solution, by the trace theorems above.
The real hypotheses are the cofinal budgets and the quiet cuts. They are not proved for arbitrary critical data,
and the README says so.

Combined reading. Take 0 < μ < 1 and a critical solution that cannot be continued past T. Then its terminal trace
exists, keeps all of the physical energy and has sup_k v_k = +∞. Remote shells also flip from negative to positive
arbitrarily close to T. Conversely, suppose one proves sup_k max(v_k, 0) < ∞ for every critical solution on a
finite maximal interval. Then `extend_of_bounded_positive_terminal_trace` gives global regularity.

## What is still missing for the Kiselev–Zlatoš question

1. **Rule out the remaining scenario:** a terminal trace that is unbounded above, with remote sign flips arbitrarily
   late. The chain has several sufficient conditions: a positive-age exposure bound, a Type-I bound on the positive
   part, a cofinal return budget and cofinal quiet cuts. None of them is proved for arbitrary critical data.
2. **An upper bound on effective seed debt and return charges.** The Jensen estimate in the README is a lower bound.
   The README states that a matching global upper bound is still open.
3. **More than coldness.** Coldness and angular concentration are not enough by themselves (cold-band
   counterexample). A proof has to use more of the trajectory, for example the cofinal preheating chain, which the
   counterexample's docstring leaves out.
4. **No blow-up candidate.** Nothing constructs a solution whose positive trace is unbounded. In Stage 11's numerics
   (power-law fuel, in H^α only), the critical norm grows along 300-site chains for p < 1, but no finite-time
   blow-up appears.
5. **Paper-only parts.** `notes/ExposureWindows.md` and `notes/WeightedTailMoment.md` (the sparse-dip example and
   refinements) are not formalized. The README says so.

## Bookkeeping issues (no effect on correctness)

1. `scripts/AuditAxioms.lean` has 239 required names. It omits most headline theorems:
   - `exists_terminal_coordinate_trace`, `no_physical_terminal_defect` and `extend_of_terminal_trace_no_defect`
   - `extend_of_bounded_terminal_trace`, `extend_of_bounded_positive_terminal_trace` and
     `extend_of_eventually_nonpositive_terminal_trace`
   - `terminal_trace_and_sign_flip_obstruction`
   - the three theorems in `TerminalReturnBudget.lean`
   - `cold_receiver_alone_does_not_bound_effective_excess`

   Only the Type-I and log-log theorems are listed. The audit checks every declaration in the `Obukhov` modules, so
   all of them are covered. Listing them would still make a rename or a deletion fail CI.
2. `verification.json` lists 6 files under `mathlib.cache_sources`. Eleven newer files also import Mathlib directly:
   `AdjacentDebtJensen`, `ExactConeMaxima`, `FlipSuccessorFirstHit`, `NormalizedTailMaxima`, `PhysicalSaturation`,
   `PositiveTerminalTrace`, `PureNegativeTerminalFlux`, `TerminalLogBounds`, `TerminalTrace`, `UndampedMajorant`
   and `UpstreamLogTerminal`. Among their imports are `Dini`, `Tannery` and `Pi.Bounds`.
   - CI at `6af7139` still passed, in about 25 minutes, with an Actions cache hit.
   - With a cold cache, those Mathlib modules may be compiled from source.
3. For the 24 red commits, the README records rest on local runs only. CI first checked them at `6af7139`.

## Integration

- The chain starts with the dot barrier `a74469d` and the valleys `87e9fc1`. This is option 0 of the open barrier
  decision. The Codex barrier branch also declares `Obukhov.barrier_global`, so it cannot be imported alongside.
- Stage 11's `Obukhov/Tail.lean` builds on top of `6af7139` with no name clashes (build only, see above).
- Merging Stage 11 with the chain needs text merges in five files:
  - `README.md`, where both append after §14
  - `HANDOFF.md` and `RESEARCH_INDEX.md`
  - `Obukhov.lean` and `scripts/AuditAxioms.lean`

## Unresolved

- Mark's decision on how the chain enters PR #3.
- Item 1 of "What is still missing".
