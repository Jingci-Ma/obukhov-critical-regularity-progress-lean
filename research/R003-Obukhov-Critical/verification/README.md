# Verification logs

These logs record builds and axiom audits that were run before this repository was created. They are kept
as written. Each log names the commit it checked and the Lean and Mathlib versions.

- `2026-12-10-cloud-container*.log` and `2026-12-11-cloud-container-merge.log`: runs by Claude in a Linux
  cloud container, one for each stage and one for the merge of 2026-12-11.
- `2026-12-10-dot-*.log`: logs that came with the branches written with ChatGPT (Dot). They do not name the machine
  they were run on, and their axiom audits cover only the new or changed modules. The full audit of the
  merged tree is in the merge log.
- Commit IDs, branch names and GitHub Actions run IDs in these logs refer to the private development
  repository and cannot be opened here.

The current record is the GitHub Actions history of this repository, which runs `scripts/verify.py` (build
with warnings as errors, source scan and full axiom audit) on every push.
