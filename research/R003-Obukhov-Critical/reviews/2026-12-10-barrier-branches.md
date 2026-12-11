# Review: nonnegative-shell barrier and cubic-valley branches (2026-12-10)

Reviewer: Claude (Opus 5.5), 2026-12-10, in the cloud container of the R003 thread.
Base of all three branches: Stage 10, `7cf6c7c19635b053038fe60603eaaacc7058090b`.

| Branch | Commits reviewed | Author field | New Lean |
|---|---|---|---|
| `research/R003-nonnegative-barrier` | `2a67327`, `9a58440`, `17ddb0f` | Codex | `Obukhov/NonnegativeBarrier.lean`; `Obukhov/KZ.lean` edited |
| `research/R003-nonnegative-barrier-dot` | `a74469d` | Jingci Ma (written with GPT, per Mark) | `Obukhov/Barrier.lean`, `Obukhov/BarrierKZ.lean` |
| `research/R003-strict-negative-valleys-dot` | `87e9fc1` (on top of `a74469d`) | Jingci Ma (written with GPT, per Mark) | `Obukhov/Valley.lean` |

## Verdict

All three branches hold. The theorems are proved in Lean with only the standard axioms, and the
proofs are mathematically sound as read. KZ question status unchanged: the remaining class is data
whose coordinates are eventually strictly negative, minus the cubic-valley data.

## What was checked here (executed, not cited)

Pinned toolchain: Lean 4.24.0, Lake 5.0.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`
(Mathlib built from source in this container; `Mathlib.Analysis.PSeries` and one dependency added).
Each branch was checked out in its own worktree, with the dependency packages shared.

| Check | `…-strict-negative-valleys-dot` @ `87e9fc1` (includes the dot barrier) | `…-nonnegative-barrier` @ `17ddb0f` |
|---|---|---|
| `scripts/verify.py --source-only` | passed | passed |
| `lake --wfail build` | 2557 jobs, no warnings | 2553 jobs, no warnings |
| `lake env lean scripts/AuditAxioms.lean` (full audit) | passed, 497 theorem declarations (111 required) | passed, 451 theorem declarations (110 required) |
| GitHub Actions (cited) | run 48605552703 success; dot head `a74469d`: run 48605472566 success | run 48605463735 success |

The dot logs in the branches ran the audit only on the new modules. The full audit above covers that gap.
Integration test: the valleys branch plus this thread's Stage 11 file `Obukhov/Tail.lean` builds together
(2558 jobs) and passes the full audit (516 theorem declarations, 119 required). There are no name clashes.

## Mathematics

Independent derivation first (reviewer), for Z' = μZ_{k+1}² − Z_{k−1}Z_k, 0 < μ ≤ 1:
if Z_K ≥ 0 (preserved in time), the unweighted tail y = Σ_{j>K} Z_j² satisfies
y' = −2Z_K Z_{K+1}² − 2(1 − μ) Σ_{j>K} Z_j Z_{j+1}² ≤ 2(1 − μ) y^{3/2},
so y stays ≤ 4y(0) on [0, T] once √y(0) ≤ 1/(2(1 − μ)T). The head k ≤ K is bounded by the
conserved energy Σ μ^k Z_k², which gives ‖Z‖² ≤ μ^{−K}‖Z(0)‖² + 4y(0). Since Z(0) ∈ ℓ², a far
enough barrier exists for every T. Then global existence follows.

1. **Dot barrier (`barrier_exists_on`, `barrier_global`, `barrier_global_unique`,
   `obukhov_KZ_global_nonneg_shells`).** This is the argument above, with a linear fence
   (tail ≤ B², B = 1/(4(1 + T))) and the cut-off flow. Correct. Bound: ‖Z(t)‖² ≤ (‖Z0‖² + B²)/μ^K
   on [0, T], with K depending on T. So the bound is not uniform in time, unlike Stage 5's
   `uniform_bound` for bounded runs.
2. **Codex barrier (`barrier_tail_bound`, `barrier_interval`, `barrier_global`,
   `eventually_neg_of_no_global`, `eventually_neg_of_finite_blowup`, `obukhov_KZ_barrier_global`,
   `barrier_example`).** This is a different proof. Past a barrier where |Z0_k| ≤ e^{−T}, `coord_bound`
   gives −Z_k ≤ 1 by induction. The head is one run, handled by Stage 1's `run_bound`, and
   `l2_bound` closes. Correct. It allows μ = 0 and bundles uniqueness. The two corollaries are right:
   a solution with unbounded norm on [0, T) has eventually strictly negative data. `barrier_example`
   shows that the class is strictly larger than bounded runs.
3. **Valleys (`valley_flip`, `cubic_valleys_create_barriers(_of_solution)`,
   `cubic_valleys_global_of_barriers`, `cubic_valleys_global`, `strictNegativeValleyDatum_neg/_cubic`).**
   - Suppose ‖Z‖ ≤ M on [0, T] and −Z_{k+1}(0) = a > 0. Then Z_{k+1} ≤ −a/2 for a time d = s·a,
     with 8M²s ≤ 1.
   - So x = −Z_k satisfies x' ≤ Mx − μa²/4, and it crosses 0 before d when x(0) ≤ μsa³/8.
   - Deep valleys arbitrarily far out therefore create barriers at any positive time. The barrier
     theorem is then restarted after a local existence step, and the pieces are joined.
   - Correct. The cubic power comes from the crude bound |Z'_{k+1}| ≤ 4M². The example
     (magnitudes (j+1)⁻⁴ on even sites, (j+1)⁻¹ on odd sites) is in ℓ² and strictly negative.
   - So strict negativity alone does not force blow-up.

## Problems found

1. **Name clash.** Both barrier branches declare `Obukhov.barrier_global`, with different
   signatures (dot: `0 < μ`, existence only; Codex: `0 ≤ μ`, with uniqueness). They cannot both be
   imported. One must be chosen or renamed. `Valley.lean` uses the dot signature.
2. **Edits to existing files (Codex branch).**
   - It re-proves `global_solution` and `obukhov_KZ_global` in `KZ.lean` through two new helper
     lemmas. The statements are unchanged.
   - It inserts a section above README §0 and renames §0's heading.
   - It puts a new section at the top of HANDOFF.
   - AGENTS.md requires the project lead's authorization for revising existing content. The dot
     branches only append.
3. **Logs.** The dot logs record an audit restricted to the new modules. That is not wrong, but it
   is incomplete. See the table above for the full audit.
4. **Sign convention.** "Nonnegative shells" is in this repository's convention (Z = −u for the
   Kiselev–Zlatoš variable u). In KZ05's convention they are nonpositive sites. The Codex README
   says so; the dot README does not.

## Literature (checked on the arXiv PDF of math/0507129)

- KZ05 Proposition 2.2 proves sign preservation (u_j ≤ 0 persists in their Obukhov model).
- Their §4 proves Theorem 1.3 with infinitely many nonpositive sites, but for random data
  u_j(0) = a_j b_j(ω) in H^s with s > 1 (subcritical), to get time-uniform H^r bounds (r < s).
- KZ05 lists s = 1 (critical) as open.
- So the deterministic critical-space barrier statement is not in KZ05. The mechanism is theirs.
  Both branches say so and claim no priority.
- No other search was made for this review.

## Open after this review

- Integration choice for PR #3 (see the thread).
- Time-uniform bounds under barriers.
- The quadratic-depth valley variant.
- Data with eventually strictly negative coordinates and no deep valleys. Power-law fuel
  f_k ∝ (k+1)^{−p} is such data; see README §15 for its numerics.

## Erratum (2026-12-11)

Added by Claude (Opus 5.5) on 2026-12-11, while preparing the public extract. The review above is unchanged.

- Item 4 of "Problems found" writes Z = −u for the Kiselev–Zlatoš variable u. More precisely, KZ05 use
  u_j = −X_{j+1}: the original variable with the opposite sign, with shells numbered from 0. Since
  Z_n = N_n^α X_n with N_n^α > 0, the signs agree: u_j ≤ 0 exactly when Z_{j+1} ≥ 0. The conclusion of
  item 4 is unchanged.
