# Lean formalization of progress on critical-space regularity for the inviscid Obukhov model

[![Lean verification](https://github.com/Jingci-Ma/obukhov-critical-regularity-progress-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Jingci-Ma/obukhov-critical-regularity-progress-lean/actions/workflows/lean.yml)

This is an informal side project. It collects Lean 4 proofs, numerical experiments and written arguments about one
open question, produced by AI agents under the direction of Jingci Ma. **Update, 11 December 2026:** the repository
now contains a Lean-verified proof of global existence and uniqueness for every datum in the critical space
(`KZ_critical`, see below), a statement matching the Kiselev–Zlatoš question. It has not yet been reviewed by experts,
and the only informal account of the argument is a sketch written by an agent from the Lean source
([`notes/AstraGlobalSketch.md`](research/R003-Obukhov-Critical/notes/AstraGlobalSketch.md)). The earlier Lean results (partial answers,
continuation criteria and necessary conditions) are kept below. No mathematician has reviewed the work. See [How this was made](#how-this-was-made).

## The question

The inviscid Obukhov dyadic model, in the form used by Cheskidov, Dai and Palasek (arXiv:2609.26790, eq. (85)), is

X_n' = N_n^α X_{n+1}² − N_{n−1}^α X_{n−1} X_n,  n ≥ 1,  X_0 = 0,  N_n = λ^n,  λ > 1,  α > 0.

Its critical space is H^α, with ‖X‖²_{H^α} = Σ_{n≥1} N_n^{2α} X_n². Kiselev and Zlatoš (IMRN 2005,
arXiv:math/0507129) asked whether every datum in H^α gives a global solution. Cheskidov, Dai and Palasek
(Remark 1.9(iv)) still list the question as open.

With Z_n = N_n^α X_n the model becomes

Z_n' = μ Z_{n+1}² − Z_{n−1} Z_n,  n ≥ 1,  Z_0 = 0,  on ℓ², with μ = λ^{−2α} ∈ (0, 1).

The physical energy Σ μ^n Z_n² is conserved, and the critical norm of X is the ℓ² norm of Z. Data with nonnegative
coordinates give global solutions; the difficulty is negative coordinates.

**Conventions.**
- Signs and shell numbers on this page follow Cheskidov, Dai and Palasek. Shells start at n = 1, and X_0 = Z_0 = 0 is
  a fixed boundary value.
- Kiselev and Zlatoš write the model for u_j = −X_{j+1}, j ≥ 0. That is the original variable X with the opposite
  sign, and with shells numbered from 0. Their λ is λ^α here, and their H^1 is H^α here. Their nonpositive sites
  u_j ≤ 0 are the nonnegative coordinates X_{j+1} ≥ 0, or equivalently Z_{j+1} ≥ 0, here.
- The Lean code numbers shells from 0, as Kiselev and Zlatoš do, and keeps the signs of this page. Lean's `z k` is
  Z_{k+1} here. So in Lean's numbering Z_0 is the first evolving shell, and the fixed zero is Z_{−1}
  (`prev z 0 = 0`). The statements below use the numbering of this page.

## What is proved in Lean

Lean checks every result in this section, with Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
No proof uses `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions checks
this on every push to this repository, and the badge at the top shows the latest result. These Lean sources passed
it here on 11 December 2026: the source scan, a build with warnings treated as errors (2697 jobs) and the axiom
audit for 1875 theorem declarations, 271 of them required by name, including the global result below.

**Global well-posedness for all critical data (added 11 December 2026, not yet reviewed by experts)**
- For every λ > 1 and α > 0 and every datum X(0) ∈ H^α there is a solution that is a Kiselev–Zlatoš solution in
  C([0, T]; H^α) on every [0, T], and any other such global solution with the same datum coincides with it for all
  t ≥ 0 (`Obukhov.Astra.KZ_critical`). There is no hypothesis on the datum beyond membership in H^α.
- In the rescaled variables: for 0 < μ < 1 and every Z(0) ∈ ℓ² there is a unique Z : [0, ∞) → ℓ² that is
  differentiable in ℓ² and solves Z' = F_μ(Z) (`global_critical`, `wellposed_critical`).
- The key step is `extend_critical`: every solution on a half-open interval [0, T) extends past T, with no sign or
  decay hypothesis. It combines the terminal-trace results below with new arguments in `Obukhov/Astra*.lean`.
- The definitions these statements use (`L2`, `F`, `Xrhs`, `Hnorm2`, `KZSol`) are the ones used by every other result
  on this page; they were not changed. The proofs were written by ChatGPT (see [How this was made](#how-this-was-made)).
  Lean checks the statements as written. Whether they match the question as Kiselev and Zlatoš meant it is a
  judgment made in this repository's review, recorded in `research/R003-Obukhov-Critical/README.md` §17.

**Earlier main result: nonnegative coordinates far out give a unique global solution**
- Suppose the datum has nonnegative coordinates arbitrarily far out: for every N there is a K ≥ N with Z_K(0) ≥ 0.
  Then the solution exists for all t ≥ 0 and is unique (`barrier_global`, `barrier_global_unique`). The same holds in
  the original variables, for the Kiselev–Zlatoš notion of solution in C([0, T]; H^α)
  (`obukhov_KZ_global_nonneg_shells`).
- Nonnegative coordinates stay nonnegative (`coord_nonneg`; Kiselev and Zlatoš, Proposition 2.2), so far-out
  nonnegative coordinates act as barriers. Kiselev and Zlatoš used infinitely many such sign barriers in §4 of their
  paper, for random data in H^s with s > 1 in their normalization, to get bounds that are uniform in time. Here the
  same mechanism gives global existence and uniqueness for deterministic data at the critical endpoint s = 1. It does
  not give their uniform bounds. The endpoint statement is not in their paper; no wider literature search was made
  for it.
- Before the global result above, this was the strongest statement here: a finite-time breakdown could only start
  from a datum whose coordinates are all negative from some shell on.

**Other global results**
- If every run of consecutive negative coordinates of the datum has length at most L, the solution also obeys
  ‖Z(t)‖ ≤ μ^{−L/2}‖Z(0)‖ for all t ≥ 0 (`global_solution`, `global_unique`, `uniform_bound`). The same holds in the
  original variables, for the Kiselev–Zlatoš notion of solution (`kz_iff`, `obukhov_KZ_global`). Such data have
  nonnegative coordinates arbitrarily far out, so the new information is the bound, which is uniform in time.
- Data with deep valleys give unique global solutions, even when every coordinate is negative.
  - Cubic valleys (`cubic_valleys_global`): for every ε > 0 and every N there is a k ≥ N with Z_{k+1}(0) < 0 and
    −Z_k(0) ≤ ε |Z_{k+1}(0)|³.
  - Quadratic valleys (`quadratic_valleys_global`): there is a C > 0 such that for every ε > 0 and every N there is a
    k ≥ N with Z_{k+1}(0) < 0, −Z_k(0) ≤ ε Z_{k+1}(0)² and |Z_n(0)| ≤ C |Z_{k+1}(0)| for all n ≥ k.
  - In both cases the valleys produce nonnegative coordinates arbitrarily far out at every positive time
    (`cubic_valleys_create_barriers`, `quadratic_valleys_create_barriers`), and the main result applies.
  - Explicit data with every coordinate negative satisfy each condition (`strictNegativeValleyDatum_cubic`,
    `strictNegativeQuadraticDatum_quadratic`). The quadratic example does not satisfy the cubic condition
    (`strictNegativeQuadraticDatum_not_cubic`), so the quadratic result covers data that the cubic one does not.

**Obstructions and limits**
- Exact self-similar blow-up is ruled out under a decay condition. Take the model on the two-sided lattice ℤ and a
  solution of the form Z_k(t) = g(b^k (T − t))/(T − t) with b > 1. If its high modes tend to zero uniformly over one
  self-similar period, t₀ ≤ t ≤ T − (T − t₀)/b, the solution vanishes identically (`no_selfSimilar`). The decay
  condition cannot be dropped: the constant profile Z_k(t) = −1/((1 − μ)(T − t)) is an exact self-similar blow-up
  (`besov_selfSimilar`). This profile is on the two-sided lattice and is not in ℓ², so it is not a counterexample to
  critical-space global regularity.
- No bound on ‖Z(t)‖ for all t ≥ 0 that depends only on ‖Z(0)‖ exists. For every M, some datum with ‖Z(0)‖ ≤ 1 has a
  global solution whose norm exceeds M at some time (`unbounded_inflation`). The theorem does not say when this
  happens, so it does not give large growth within a fixed time window.

**Continuation criteria and necessary conditions for a breakdown at a time T (0 < μ < 1)**

These results were proved before the global result above, as conditions that a breakdown would have to meet. The
global result shows that no breakdown occurs; they remain correct as stated, and the Astra proof builds on several
of them.
- A bound on the negative exposures ∫₀ᵀ (Z_j)⁻ that is uniform in j bounds the critical norm on [0, T]
  (`tail_growth`, `norm_sq_le_of_exposure`). A bounded norm gives continuation (`extend_of_preterminal_norm_bound`).
- Every coordinate has a limit as t → T (`exists_terminal_coordinate_trace`). The physically weighted coordinates
  μ^{n/2} Z_n converge coordinatewise to an element of ℓ² (`exists_terminal_physical_trace`), and for 0 < μ < 1 no physical energy is
  lost at T (`no_physical_terminal_defect`).
- The solution continues past T if the terminal trace is bounded above
  (`extend_of_bounded_positive_terminal_trace`). Three special cases also have their own theorems: the
  trace is bounded (`extend_of_bounded_terminal_trace`), it is eventually ≤ 0
  (`extend_of_eventually_nonpositive_terminal_trace`), or it is in ℓ² and carries the physical energy of the datum
  (`extend_of_terminal_trace_no_defect`).
- So a breakdown needs a terminal trace that is unbounded above (contrapositive of
  `extend_of_bounded_positive_terminal_trace`). The theorem `terminal_trace_and_sign_flip_obstruction` states, for a
  solution that cannot be continued past T, that the trace is unbounded in absolute value and that shells arbitrarily
  far out flip from negative to positive arbitrarily close to T.
- At a breakdown, the negative parts must also violate a Type-I rate and, for small enough constants, a log-log rate
  (`extend_of_typeI_negPart`, `exists_loglog_negPart_violation`).
- An explicit global solution shows that coldness and angular concentration alone cannot give a datum-independent
  bound (`cold_receiver_alone_does_not_bound_effective_excess`).

The project README also proves conditional estimates on the dynamics of negative fronts (Stages 6–10). They hold
under hypotheses that the numerics check only after the fact.

## What is still missing

- Expert review of the global result above, and a full informal proof of it written by a person. A step-by-step
  sketch mapped to the Lean lemmas is in [`notes/AstraGlobalSketch.md`](research/R003-Obukhov-Critical/notes/AstraGlobalSketch.md). Until then it should be read as a
  machine-checked claim, not as an accepted theorem.
- Before the Astra files were added, this section said that either of two bounds would settle global regularity:
  a bound on the positive part of the terminal trace, or a bound on the negative exposures uniform in j. The Astra
  proof rules out a nonextendible solution directly (`extend_critical`); it does not prove the second bound.

- Before the Astra files, the simplest data that no global result here covered were negative tails without deep
  valleys, such as Z_n(0) = −(n+1)^{−p} with p > 1/2. The global result covers them.

## Numerical evidence (not proofs)

- A single negative run of length L with unit critical norm reaches a critical norm of about e^{0.3L} (L ≤ 64). So
  the norm can grow a great deal before it decays.
- Finite truncations (μ = 1/4, 200 or 300 shells) were run with negative power-law tails, which lie in H^α but in no
  smoother space, and unit critical norm. The critical norm was recorded each time the front flipped a shell. For
  p = 0.6 it fell from 0.35 to 0.31 (shell 57) and then rose to 0.55 by shell 294. For p = 0.75 it fell from 0.34 to
  0.16 (shell 86) and rose only to 0.18 by shell 194. For p = 1 it fell to about 0.073 and kept decreasing. These are
  observations from three runs, not a trend for all p. No finite-time blow-up appeared in any run.

These runs predate the Lean proof and are consistent with the global well-posedness proved there (see the global
result above). The experiments are in
`research/R003-Obukhov-Critical/numerics/`, with their outputs.

## Verify

Requirements: Python 3.11 or later, Git and elan. From the repository root:

```
python scripts/verify.py --project research/R003-Obukhov-Critical
python scripts/verify.py --source-only
```

Or, inside `research/R003-Obukhov-Critical`:

```
lake exe cache get <the files listed under mathlib.cache_sources in verification.json>
lake --wfail build
lake env lean scripts/AuditAxioms.lean
```

Do not run `lake update`: the Lean toolchain and the Mathlib revision are pinned. GitHub Actions runs the same
pipeline on every push (`.github/workflows/lean.yml`).

## Layout

| Path | Contents |
| --- | --- |
| [research/R003-Obukhov-Critical/README.md](research/R003-Obukhov-Critical/README.md) | Full record, stage by stage: statements, proofs, numerics, literature notes |
| [research/R003-Obukhov-Critical/HANDOFF.md](research/R003-Obukhov-Critical/HANDOFF.md) | Summary of verified results, limitations and next steps |
| `research/R003-Obukhov-Critical/Obukhov/` | Lean sources (142 modules) |
| `research/R003-Obukhov-Critical/scripts/` | The axiom audit and five auxiliary audit scripts |
| `research/R003-Obukhov-Critical/numerics/` | Python experiments and their outputs |
| `research/R003-Obukhov-Critical/notes/` | Arguments not yet formalized |
| [reviews/](research/R003-Obukhov-Critical/reviews/README.md), [verification/](research/R003-Obukhov-Critical/verification/README.md) | Cross-reviews and verification logs, as written in the development repository |
| [RESEARCH_INDEX.md](RESEARCH_INDEX.md) | Summary record of the project |
| `scripts/verify.py`, `.github/workflows/lean.yml` | Build and audit pipeline used by GitHub Actions |

## How this was made

> **How this project was conducted.** I chose the Obukhov problem from an AI-generated survey, decided which
> directions to pursue, and set the rules for what could be included in this release. Claude and ChatGPT explored proof
> strategies and wrote the Lean formalizations on separate branches, and Claude ran the numerical experiments. For
> the nonnegative-shell result, I asked for an independent branch from Stage 10 so that it could be developed and
> checked without changing the existing line of work. Claude's review of that branch, and the review of this
> release, separate the deterministic critical-space statement from the sign-barrier argument that Kiselev and
> Zlatoš already used.
>
> For the formal results, I required a pinned Lean and Mathlib build and an axiom audit. The agents also reviewed the
> statements and their relation to the literature. Lean checks the formal statements as written; it does not check
> whether the README describes them accurately or whether the results are new. This release has not undergone
> independent expert review.
>
> — Jingci Ma

It is an informal project, and most of the work took place on 10 and 11 December 2026.

**Who did what**
- **Jingci Ma** made the decisions above; the agents wrote the mathematics and the Lean code. Other decisions:
  - Ran ChatGPT and OpenAI Codex on separate branches, in parallel with Claude's later stages. They produced two
    independent Lean proofs of the nonnegative-shell result. After Claude's review, Jingci Ma merged the ChatGPT chain,
    which carries one of them. That earlier Codex proof is not included; later Codex work (the Astra files below) is.
  - Pinned Lean 4.24.0 and this Mathlib revision, and required a checkpoint on its own branch after every stage and
    records that keep verification runs that were executed apart from runs that are only cited.
- **Claude Code with Claude Opus 5.5 (Anthropic)**, working in a Linux cloud container, prepared the survey and wrote
  Stages 1–11 of the project README: the arguments, the Lean proofs and the numerical experiments (Python with NumPy
  and SciPy). It also wrote the reviews in `reviews/`, the verification logs of its own runs, and most of this page.
- **ChatGPT (Dot and its subagents)** developed and formalized the barrier, valley, exposure and terminal-trace
  results, with their Lean proofs and the paper notes in `notes/`. These are the project README sections from "Stage
  10 independent extension" through "Relative physical tail at the remaining-time scale". Its branches were committed
  from Jingci Ma's account. Exact model versions for the Dot runs were not verified. ChatGPT also reviewed drafts of
  this release, and its corrections are included.
- **OpenAI Codex (6.3 Astra)** wrote the 12 files `Obukhov/Astra*.lean`, which prove global well-posedness for all
  critical data on top of the terminal-trace results. Claude checked the statements against the definitions and the
  Kiselev–Zlatoš question, rebuilt them from source and ran the axiom audit; no person has reviewed the argument.
- **OpenAI Codex**, in an earlier and separate run, produced an independent proof of the nonnegative-shell result
  (nonnegative coordinates arbitrarily far out). That proof is not included; the ChatGPT proof of the same result is.
  It is a different piece of work from the Astra files above, which are included.

**The working loop**
1. Jingci Ma names a direction, usually in a sentence, or tells an agent to continue or stop.
2. An agent works on its own branch. It writes the argument, runs numerics where they help, and formalizes the
   result in Lean.
3. The acceptance gate is mechanical. The project must build with warnings treated as errors, contain no `sorry`,
   `admit` or new axioms, and pass the axiom audit. The agent records the run in `verification/`.
4. Claude reviewed the ChatGPT and Codex branches before any merge. Claude's own stages had no separate review by
   another agent.
5. Jingci Ma decides what to merge. After each stage the agent leaves a checkpoint (`HANDOFF.md`) that another agent
   can pick up.

**What was checked, and by whom**

| Claim | Checked by |
| --- | --- |
| Every Lean theorem is proved and uses only `propext`, `Classical.choice` and `Quot.sound` | Lean, on every push to this repository (GitHub Actions) |
| A Lean statement says what the prose claims | The agents only (project README §5 and the reviews) |
| The paper proofs in `notes/` and the conditional estimates of Stages 6–10 | The agents only |
| `KZ_critical` matches the Kiselev–Zlatoš critical question | Claude only (project README §17); no expert yet |
| Literature and novelty comments | The agents only, against the papers they name |
| Numerical experiments | Not checked independently; scripts and outputs are in `numerics/` |

**Records**
- `research/R003-Obukhov-Critical/verification/`: build and audit logs, stage by stage.
- `research/R003-Obukhov-Critical/reviews/`: Claude's reviews of the ChatGPT and Codex branches.
- The project README and `HANDOFF.md`: the stage-by-stage record, with notes on which sections came from ChatGPT.
- The GitHub Actions history of this repository: the current build and audit.
- In the records, "Mark" is Jingci Ma and "GPT" is ChatGPT (Dot). Work "written by Mark with GPT" or "written with
  GPT" was written by ChatGPT under that direction.

## About this repository

- **Source.** This is a single-project extract of a private development repository, without its history.
  - The records name branches, commits, a pull request (#3), other projects (R001, R002) and GitHub Actions runs of
    that repository. None of those are public. They are kept so that the records stay as written. The Actions runs of
    this repository are the public record of the build and the audit.
  - The five auxiliary audit scripts sit at the root of the development repository. Here they are in
    `research/R003-Obukhov-Critical/scripts/`.
  - The extract contains the project as of the merge described in §16 of the project README, plus the 12 Astra files
    of §17 (Lean-verified global existence and uniqueness; not yet reviewed by experts). Other later work in the
    development repository is not included.
- **Contributing.** The contributor rules are in [AGENTS.md](AGENTS.md).
- **License and citation.** The license is Apache-2.0 ([LICENSE](LICENSE)). To cite this work, see [CITATION.cff](CITATION.cff).
