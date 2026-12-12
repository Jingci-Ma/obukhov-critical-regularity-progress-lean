# Contributor instructions

## Independent research and cross-review

- Before starting, check `git status` and record the branch and the commit. Read `RESEARCH_INDEX.md` at the repository root first, then the project's README, assumptions, literature comparison and formalization coverage.
- Each study uses one `research/RNNN-Short-Name/` directory and its own branch. When several AIs work at the same time, each creates its own worktree from the repository root with `git worktree add -b research/RNNN-short-name ../obukhov-RNNN main`. An independent reviewer can create a separate branch or worktree from the commit under review.
- Preserve the original proofs, research conclusions, review comments and commit history. Revising existing mathematical content requires the project lead's authorization. A new review record states the commit reviewed, the author or model, the date, the conclusion and the unresolved issues.
- A cross-reviewer first derives the results independently from the theorem statements and hypotheses and records them, and only then compares them with the original derivation. A disagreement is backed by concrete formulas, counterexamples, page references in the literature or Lean declarations, and both sides' records are kept.
- For every conclusion, state the conditions, normalization, order of limits and scope of verification. Keep analytic derivations, numerical experiments and Lean verification apart. A judgment of novelty cites the original literature and states how far it was checked. Project-specific limitations go in the project README and the research index.

## Formal verification

- Do not run `lake update`, change `lean-toolchain`, modify Mathlib revisions, or regenerate dependency lockfiles without explicit user authorization. Preserve the pinned Lean 4.24.0 toolchain and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
- Each project keeps its own `lean-toolchain`, Lake configuration and `scripts/AuditAxioms.lean`. A project that uses Mathlib records the actual Git commit and the cache entry files in its `verification.json`. Check and commit the `lake-manifest.json` that Lake generates.
- Run `python scripts/verify.py --project research/RNNN-Short-Name` from the repository root. Without `--project` it verifies every project. Offline, use `--source-only` for the source scan.
- The axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`. Check the transitive dependencies of every declaration in the Lean environment, private helper theorems included. The audit must reject placeholder proofs and extra axioms, and must print the declarations and dependencies involved.
- Import the submodules under review from the project's library root. When adding a separate library, update the project's audit imports, module prefixes and list of core theorems. A report gives the commit, the tool versions, the commands run and the results. When citing an earlier verification, name its source, and mark any step that was not run as not yet verified.

## Commits and review

- Before committing, check `git diff --cached --stat` and the staged content. Keep source files, review reports, the inputs needed to reproduce experiments, and dependency lockfiles. Caches, build products, virtual environments and credentials are excluded by the root `.gitignore`.
- Commit project files on a separate branch. In the pull request, update the index and link the verification and review records. If the remote has diverged, inspect both histories first. GitHub Actions reports the build and axiom-audit results for each project.
