# R003 handoff — inviscid Obukhov model, critical space H^α

Checkpoint date: 2026-12-11 (Stage 11: long chains, tail growth through negative exposure, critical-fuel numerics; reviews of Mark's barrier branches on 2026-12-10 and of the terminal-trace chain on 2026-12-11; Mark's chain merged into this branch at `81424bb` on 2026-12-11). In the development repository: branch `research/R003-obukhov-critical` (PR #3, not merged).
Read `README.md` in this directory for the full mathematics, sources and numerics.

## Question

Kiselev–Zlatoš (IMRN 2005, arXiv:math/0507129) asked whether data in the critical space H^α
give global solutions of the inviscid Obukhov model. Cheskidov–Dai–Palasek
(arXiv:2609.26790, Rem. 1.9(iv), Sept 2026) listed it as open. **Update 2026-12-11:** the files `Obukhov/Astra*.lean` prove in
Lean that every H^α datum has a unique global solution, for every λ > 1 and α > 0
(`Obukhov.Astra.KZ_critical`). This is a Lean-verified proof of a statement matching the KZ05
question; it has not yet been reviewed by experts. See README §17.

**Next steps.** A sketch of the Astra argument is in `notes/AstraGlobalSketch.md`. Have it and the proof read by a mathematician,
and compare it with KZ05 and CDP26. The rest of this file describes the state before §17.

## Verified results (Lean 4.24.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`)

All of the following are proved with no `sorry`, and their axioms are only `propext`,
`Classical.choice` and `Quot.sound`.

- **Rescaled system** (`Xrhs_rescale`). Z_n = N_n^α X_n gives Z' = μ Z_{n+1}² − Z_{n−1} Z_n on ℓ², with μ = λ^{−2α}.
- **Vector field** (`norm_F_le`, `F_lip`, `continuous_F`). The field is continuous and locally Lipschitz on ℓ².
- **Critical-norm identity** (`inner_F`).
- **Coordinatewise comparison and sign preservation** (`coord_le`, `coord_nonneg`).
- **Main partial result.** If every run of consecutive negative coordinates of the datum has length ≤ L, the solution is global and unique.
  - `global_existence`, `unique`: on each [0,T].
  - `global_solution`, `global_unique`: on [0,∞).
- **Same result in the original variables and the Kiselev–Zlatoš notion of solution.**
  - `kz_iff`: C([0,T]; H^α) plus coordinatewise equations is equivalent to an ℓ² C¹ solution.
  - `obukhov_global`, `obukhov_KZ_global`: the main result stated in these terms.
- **Audit (Stage 1, historical).** `scripts/AuditAxioms.lean` checks every declaration in the `Obukhov` modules, and 28 required core theorems. It passed for 128 theorem declarations at Stage 1. The stages below give later counts, and the repository's front README gives the current state.

- **Stage 2 (self-similar exclusion), `Obukhov/SelfSimilar.lean`.**
  - `liouville`: the profile equation f'(y) = b⁻¹ f(y/b) f(y) − μ b² f(by)², with y f(y) → 0, forces f ≡ 0 (any b > 1, 0 ≤ μ ≤ 1).
  - `no_selfSimilar`: a lattice solution Z_k(t) = g(b^k (T−t))/(T−t) on ℤ with uniformly vanishing high modes over one period is identically 0. So no exact self-similar blow-up from critical (even c_0) data.
  - `besov_selfSimilar`: the constant profile −1/((1−μ)(T−t)) is an exact self-similar blow-up, so the tail hypothesis is needed.
  - Audit now passes for 148 theorem declarations (33 required). Log: `verification/2026-12-10-cloud-container-selfsimilar.log` (cloud container, `lake --wfail build` 2545 jobs).

- **Stage 3 (norm inflation), `Obukhov/Inflation.lean`.**
  - `run_inflation`: datum = −a on L consecutive shells and ‖Z(t)‖ ≤ M up to the Riccati time 1/((1−μ)a) imply (1−μ) a (L − 2) < 187 M.
  - `unbounded_inflation`: for every M some datum with ‖Z0‖ ≤ 1 has a global solution that exceeds norm M. So no a-priori bound in terms of the critical norm alone exists.
  - Audit: 185 theorem declarations (37 required). Log: `verification/2026-12-10-cloud-container-inflation.log` (`lake --wfail build` 2546 jobs).

- **Stage 5 (Lyapunov functional), `Obukhov/Lyapunov.lean`.**
  - `lyap_le`: Σ μ^{r_k} Z_k(t)² is nonincreasing (r_k = initial negative run length before k) for any data.
  - `uniform_bound`, `obukhov_uniform`: runs ≤ L imply ‖Z(t)‖ ≤ μ^{−L/2}‖Z0‖ for all t ≥ 0 (time-uniform; replaces the tower bound).
  - `site_bound`, `finset_bound`: for any data, μ^{r_k} Z_k(t)² ≤ ‖Z0‖², and the norm on {r_k ≤ R} stays ≤ μ^{−R/2}‖Z0‖.
  - `tail_energy_deriv`, `tail_energy_le`: d/dt Σ_{k≥j} μ^{k−j} Z_k² = −2 Z_{j−1} Z_j².
  - Audit: 244 theorem declarations (47 required). Log: `verification/2026-12-10-cloud-container-lyapunov.log` (`lake --wfail build` 2547 jobs).

- **Stage 6 (angle bounds for one front step), `Obukhov/Exposure.lean`.**
  - `tip_exposure`: while Z_k ≥ 0 (wake) and Z_{k+1} < 0 (tip), √μ ∫ |Z_{k+1}| ≤ π/2 + ½ ∫ (Z_{k−1})⁺, for any tip size (proof: `tip_angle`, an arctan angle).
  - `tip_exposure_zero`, `tip_exposure_sharp`: without an older wake the bound is π/(2√μ), and π/2 is optimal (explicit tanh/sech solution).
  - `ignition_growth`: over a tip phase the site ahead grows by at most exp((π/2 + ½ ∫ (Z_{k−1})⁺)/√μ) (e^π ≈ 23 at μ = 1/4). This is the one-step flip lemma in amplitude form, up to the older-wake integral.
  - `pair_exposure`, `front_growth`: over two steps the site two ahead grows by at most e^{π/√μ} times an older-wake factor and a forward-leak factor.
  - `pair_energy`: Z_{k+1}² + μ Z_{k+2}² is nonincreasing during a tip phase (at most 1/√μ amplification per step).
  - `ahead_le`, `le_mul_exp_integral_Icc`: comparison tools on a general interval.
  - Audit: 319 theorem declarations (57 required). Log: `verification/2026-12-10-cloud-container-exposure.log` (`lake --wfail build` 2548 jobs).

- **Stage 7 (blocked tips), `Obukhov/Blocking.lean`.**
  - `tail_zero`: a datum that vanishes from a site j ≥ 1 on gives a solution that vanishes there too (μ > 0).
  - `blocked_tip`: from D e₀ − v₀ e₂ every solution on [0,T] keeps Z₁ ≥ 0 > Z₂, and √μ ∫₀ᵀ |Z₂| ≥ D/(√μ v₀) · (1 − exp(−μv₀²T/D)). Site 0 has no left neighbour, so this older wake never decays.
  - `exposure_unbounded`: tip phases of ℓ² solutions can have arbitrarily large exposure. So the older-wake term of `tip_exposure` cannot be dropped, and Stage 6's next step 0 has a negative answer.
  - `step_cap`: for every intermediate time t of a tip phase, μ Z_{k+2}(b)² ≤ Z_{k+1}(t)² + μ (Z_{k+2}(a) exp ∫ₐᵗ |Z_{k+1}|)².
  - `wake_le`: under an older wake ≥ q the wake stays ≤ Z_m(a) e^{−q(t−a)} + μV²/q. A blocked step leaves a small wake.
  - `older_exposure` (`older_angle`): √μ ∫ Z_{k+1} ≤ π/2 + ½ ∫ (Z_{k−1})⁺ + (μ/2) ∫ Z_{k+2}²/Z_{k+1} while Z_k ≥ 0 < Z_{k+1}. The older wake drains backward like a front, unless the site two behind shields it or the wake ahead refills it.
  - Audit: 348 theorem declarations (64 required). Log: `verification/2026-12-10-cloud-container-blocking.log` (`lake --wfail build` 2549 jobs).

- **Stage 8 (the step after a blocked one), `Obukhov/Collapse.lean`.** Notation of README §12.1: older wake D, wake P, tip v, ignition w; the step starts at a flip with tip V.
  - `tip_antitone`, `refill_le`: the tip is nonincreasing, and D(t) ≤ D₀ + μB ∫P while 0 ≤ P ≤ B. Since ∫P ≤ ln(V/v), the refill is controlled by the decay of the tip, not by the duration.
  - `pair_energy_lower`: P² + μv² ≥ R₀² − B(2D₀I + μBI²) − 2μ²∫vw², with I = ∫P.
  - `clean_angle_closed`: if DP ≤ ρ(P² + μv²), then (1 − ρ)√μ ∫v < π/2 − θ₀.
  - `clean_region_DP`, `clean_exposure`, `clean_step`, `clean_step_bound`: a step whose older wake starts below ρ_c√μV ends with new tip ≤ κV/√μ + (1 + 1/(η√μ))e^{Ξ/√μ}w₀, under one explicit inequality on (ρ_c, L, η, ρ, Ξ) with κ ≥ e^{−L} (proof: stop when v = κV, bootstrap on the exposure, `step_cap`).
  - `two_step`: after a phase ending at a flip, a clean step gives −Z_{m+4}(c) ≤ (κ/μ)v₁ + (κ/√μ)u₁ + C w₀, a contraction when κ < μ.
  - `blocked_then_clean`: after a step blocked by an older wake ≥ q, the bound holds with max((κ/μ)v₁ + (κ/√μ)u₁, v₁²/(qρ_c)) and no condition on the second step.
  - `two_step_quarter`, `blocked_then_clean_quarter` (with `exp_neg_33_20_le`): at μ = 1/4, −Z_{m+4}(c) ≤ (4/5)v₁ + (2/5)u₁ + 201e^{20}w₀ when the second step starts with older wake ≤ V/200, or the first is blocked by q ≥ 125v₁.
  - Audit: 390 theorem declarations (78 required). Log: `verification/2026-12-10-cloud-container-collapse.log` (`lake --wfail build` 2550 jobs).

- **Stage 9 (capped older wakes and shielding), `Obukhov/Shield.lean`.** Notation of README §12.1. A step is *capped* when its older wake stays ≤ δ√μV while the tip is ≥ κV.
  - `pair_energy_capped`: if 0 ≤ D ≤ D_m and 0 ≤ P ≤ B, then P² + μv² ≥ R₀² − 2D_mB∫P − 2μ²∫vw².
  - `capped_pointwise`, `capped_region_DP`, `capped_exposure`: under δ² ≤ ρ²(1 − 2δL − 2√μη²Ξ) (no refill term), DP ≤ ρR² and (1 − ρ)√μ∫v < π/2.
  - `capped_step`, `capped_step_bound`: a capped step ends with new tip ≤ κV/√μ + (1 + 1/(η√μ))e^{Ξ/√μ}w₀.
  - `capped_two_step` (second step capped) and `capped_then_any` (first step capped, second arbitrary): −Z_{m+4}(c) ≤ (κ/μ)v₁ + fuel terms.
  - `shield_cap`, `shielded_two_step`: if the site behind the older wake stays ≥ q, the older wake stays ≤ D(b) + μ²V²/q, however long the step lasts.
  - `capped_two_step_quarter`, `capped_then_any_quarter`: at μ = 1/4 with cap (3/40)V, −Z_{m+4}(c) ≤ (4/5)v₁ + (2/5)u₁ + 11e^{16/3}w₀, and ≤ (4/5)v₁ + 22e^{16/3}u₁ + w₀′. Stage 8 had 201e^{20}.
  - Audit: 418 theorem declarations (90 required). Log: `verification/2026-12-10-cloud-container-shield.log` (`lake --wfail build` 2551 jobs).

- **Stage 10 (shielded steps), `Obukhov/Sharp.lean`.** Notation of README §13.1 and §14.1. A step is *shielded* when the site E behind its older wake stays ≥ q > 0.
  - `shield_linear`: if E ≥ q, 0 ≤ P ≤ B, D ≤ D_m, r ≥ 0 and μB + rD_m ≤ rq, then D(t) ≤ D(b)e^{−q(t−b)} + rP(t). The older wake follows the wake.
  - `sharp_angle_alg`, `sharp_angle_closed`, `sharp_angle`: if D ≤ e + rP (e, r ≥ 0), then (1 − r)√μ∫v ≤ π/2 − θ(a) + ½∫e.
  - `shielded_exposure`: if μ√μV + r(D(b) + μ²V²/q) ≤ rq, then (1 − r)√μ∫_b^c v ≤ π/2 + D(b)/(2q) over the whole step (no cap, no stopping time).
  - `shielded_ignition`: the new tip is ≤ w₀ exp((π/2 + D(b)/(2q))/((1 − r)√μ)), with no term in the old tip V.
  - `shielded_then_any`: after a shielded step, −Z_{m+4}(c) ≤ (G/√μ)u₁ + w₀′, where G is that factor (no (κ/μ)v₁ term, unlike `capped_then_any`).
  - `quarter_shield_par`, `quarter_shield_exp`, `shielded_ignition_quarter`, `shielded_then_any_quarter`: at μ = 1/4 with E ≥ 3V/4 and D(b) ≤ V/32, the factor is exp(5π/4 + 5/96) ≈ 53.5 and the pair bound is 2exp(5π/4 + 5/96)u₁ + w₀′ ≈ 107u₁ + w₀′.
  - Audit: 436 theorem declarations (101 required). Log: `verification/2026-12-10-cloud-container-sharp.log` (`lake --wfail build` 2552 jobs).

- **Stage 11 (tail growth and negative exposure), `Obukhov/Tail.lean`.** T_j(z) = Σ_{k≥j} μ^{k−j} z_k², x⁻ = max(−x, 0); no sign hypotheses.
  - `tail_growth`: T_j(Z(t)) ≤ T_j(Z(0)) exp(2∫₀ᵗ (Z_{j−1})⁻) for j ≥ 1; `site_exposure_bound`: the same bound for Z_j(t)²; `sq_le_tail`: z_j² ≤ T_j(z).
  - `geom_sum_mul_one_sub`, `geom_sum_le_inv`, `sum_tailWt_le`, `sum_tail_le`: Σ_{j<N} T_j(z) ≤ ‖z‖²/(1 − μ) for 0 ≤ μ < 1.
  - `norm_sq_le_of_exposure`: if 0 ≤ μ < 1 and ∫₀ᵀ (Z_j)⁻ ≤ C for every j, then ‖Z(t)‖² ≤ (1 + e^{2C}/(1 − μ))‖Z(0)‖² on [0, T]. A blow-up needs negative exposures unbounded in j.
  - Audit: 455 theorem declarations (109 required). Log: `verification/2026-12-10-cloud-container-tail.log` (`lake --wfail build` 2553 jobs).

- **Mark's terminal-trace chain** (written by Mark with GPT; merged on 2026-12-11 at `81424bb`; reviewed in `reviews/2026-12-11-terminal-chain.md`). About 132 Lean files on top of Stage 10. Its README sections run from "Stage 10 independent extension" to "Relative physical tail at the remaining-time scale". Headline theorems (the continuation results are for an ℓ² solution on [0, T) with 0 < μ < 1):
  - `barrier_global`, `cubic_valleys_global`: cofinally many nonnegative shells, or deep cubic valleys, give global solutions.
  - `exists_terminal_coordinate_trace`, `no_physical_terminal_defect`: every coordinate has a limit at T, and no physical energy is lost there.
  - `extend_of_terminal_trace_no_defect`, `extend_of_bounded_terminal_trace`, `extend_of_bounded_positive_terminal_trace`, `extend_of_eventually_nonpositive_terminal_trace`: the solution continues past T if the trace is in ℓ², is bounded, is bounded above, or is eventually ≤ 0.
  - `terminal_trace_and_sign_flip_obstruction`: without continuation, the trace is unbounded and remote shells flip from negative to positive arbitrarily close to T.
  - `extend_of_typeI_negPart`, `exists_loglog_negPart_violation`: at a breakdown, Type-I and log-log rates of the negative parts fail.
  - `extend_of_cofinal_terminal_return_budget`, `extend_of_cofinal_quiet_terminal_cuts`, `nonextendible_cold_terminal_cut_round_trip`: return budgets and quiet cuts along remote shells.
  - `cold_receiver_alone_does_not_bound_effective_excess`: an explicit global solution showing that coldness and angular concentration alone give no datum-independent bound.
  - Merged tree: `lake --wfail build` 2685 jobs; audit 1753 theorem declarations (258 required). Log: `verification/2026-12-11-cloud-container-merge.log`.

Where these were checked:
- **Cloud container, 2026-12-10.** `lake --wfail build` and the audit passed. Log: `verification/2026-12-10-cloud-container.log`.
- **GitHub Actions** on commit `3c5acb3`. The `scripts/verify.py` pipeline (prepare, build, audit) passed for R003 and R001.

## Reproduce

From the repository root:

```
python scripts/verify.py --project research/R003-Obukhov-Critical          # full pipeline (needs elan)
python scripts/verify.py --project research/R003-Obukhov-Critical --source-only
```

Or inside this directory:

```
lake exe cache get <the files listed under mathlib.cache_sources in verification.json>
lake --wfail build
lake env lean scripts/AuditAxioms.lean
```

In the cloud container the Mathlib cache host was blocked, so Mathlib was built from
source; that takes about 1 hour on 4 cores.

Numerics (Python 3, numpy and scipy): `python numerics/front.py 0.25 0.6 600 60`, `python numerics/runs.py`,
`python numerics/singlerun2.py` (Stage 2, output in `numerics/singlerun2.out`),
`python numerics/frontsize.py 0.25 0.6 400 48 20 1 1000` and `... 0.25 0.75 ...` (Stage 4, output in `numerics/frontsize.out`),
`python numerics/flipenergy.py 0.25 0.6 300 30 1` (and `... 1000`), `python numerics/lyapcheck.py` (Stage 5, outputs `numerics/flipenergy.out`, `numerics/lyapcheck.out`),
`python numerics/exposure.py` and `python numerics/exposure2.py steady|big|random` (Stage 6, outputs `numerics/exposure.out`, `numerics/exposure2_*.out`; each part takes 1–4 minutes),
`python numerics/blocking.py block|lower|multi|fronts|random` (Stage 7, outputs `numerics/blocking_*.out`; each part takes under 10 seconds, and a rerun reproduced every output file exactly),
`python numerics/collapse.py check|window` (Stage 8, outputs `numerics/collapse_check.out`, `numerics/collapse_window.out`; each part takes under 5 seconds, and a rerun reproduced both files exactly),
`python numerics/shield.py` (Stage 9, output `numerics/shield.out`; about 2 seconds, and a rerun reproduced the file exactly),
`python numerics/sharp.py` (Stage 10, output `numerics/sharp.out`; about 4 seconds, and a rerun reproduced the file exactly),
`python numerics/chain.py` (Stage 11, output `numerics/chain.out`; about 20 seconds),
`python numerics/critical.py pow 1.0 300`, `... pow 0.6 300`, `... pow 0.75 200`, `... geo 0.95 200` (Stage 11, outputs `numerics/critical_pow1.0_K300.out`, `numerics/critical_pow0.6_K300.out`, `numerics/critical_pow0.75_K200.out`, `numerics/critical_geo0.95_K200.out`; 1.5–3.6 minutes each). A second run reproduced all five Stage 11 outputs exactly.

## Not verified / limitations

- **The general Kiselev–Zlatoš question.** Data with arbitrarily long negative runs (necessarily infinitely many negative coordinates) are not covered.
- **Numerics.** Fronts move at finite speed and no blow-up appeared. This is evidence only, not proof.
- **Stage 2 numerics.** A single run of length L with unit critical norm peaks at ‖Z‖ ≈ e^{0.3L} (L ≤ 64) at the Riccati time (4/3)√L. So no H^α a-priori bound in terms of the norm alone can exist (numerical, not proved).
- **Stage 2 Lean scope.** Only *exact* self-similar blow-up on ℤ is excluded. Approximate or discretely self-similar scenarios and front-driven blow-up are not.
- **GitHub Actions.** Stage 2 passed at `f362fbf`. Stage 3 passed at `a62f432`. Stage 4 (`a1f8208`) changes only numerics and docs. Stage 5 passed at `ac1f531`. Stage 6 passed at `b2d4723`. Stage 7 passed at `1cc9d31`. Stage 8 passed at `4c17e82`. Stage 9 passed at `cf32148`. Stage 10 passed at `7cf6c7c`. Stage 11 passed at `f542bad` (push run 48612368055, pull_request run 48612381250). Mark's chain passed at `6af7139` (run 48697946904, audit 1734 theorem declarations). The merged branch (`81424bb` and later) was pending at the time of writing; see the PR checks.
- **Stage 5 numerics** (`numerics/flipenergy.py`, `numerics/lyapcheck.py`). Per flip the front loses D = 0.748 of its tail energy, against the threshold 1 − μ = 0.75, so the amplitude factor is 1.003. The one-step lemma "D ≥ 1 − μ + δ when A/f is large" is not proved (README §9.3). Stage 6 proves it in amplitude form up to the older-wake integral (README §10); the tail-energy form is still open.
- **Stage 6 limits** (README §10.4). The older-wake integral ∫ (Z_{k−1})⁺ and the forward-leak integral ∫ Z_{k+3}²/|Z_{k+2}| are not bounded a priori. Numerically the leak is tiny and the older-wake term adds about 0.93 to the exponent on the steady front, but it is large (5.3) right after a big front collapses. The bounds compare the front with the fuel ahead; the Riccati growth of that fuel in long runs is untouched.
- **Stage 7 limits** (README §11.3).
  - The counterexample uses the boundary site 0.
  - At interior sites the exposure is also unbounded in the numerics, through the stall behind a slowly decaying wake chain, but no Lean statement covers that.
  - The two-step contraction of ln(front/fuel), which is what the numerics show, is a conjecture.
  - The Riccati growth of the fuel, the forward-leak integral and the tail-energy form are untouched.
  - The multi-step runs keep f·T ≤ 0.06, so they test the front-versus-fuel part only.
- **Stage 8 limits** (README §12.5).
  - The Lean ranges do not cover the observed pairs: at μ = 1/4 they need D₀/R₀ ≤ 0.01 at the start of the second step (observed clean steps: up to 0.09), or an older wake ≥ 125v₁ through the first step (observed blocked steps: D₀/R₀ from 1.4 to 3000).
  - The fuel constant 201e^{20} is far from the observed collapse factor e^π ≈ 23.
  - Only one pair of steps is covered. The fuel terms are preheated by earlier phases, whose exposure is unbounded when they are blocked, so the bound is not iterated.
  - That κ/μ < 1 is possible for every μ ∈ (0, 1] is a pen-and-paper argument (README §12.3); only μ = 1/4 is in Lean.
- **Stage 9 limits** (README §13.4).
  - The cap is a hypothesis. The numerics check it a posteriori: 24 of the 29 multi-step pairs are covered, with caps 0.0022–0.134. In Lean it follows only from shielding (with the observed lower bound for the site behind it holds in 9 pairs) or from Stage 8's refill bound.
  - The 5 uncovered pairs are the initial transient of runs B and D (caps ≥ 0.29). No Lean statement covers them.
  - The μ = 1/4 bounds show contraction only when the fuel is below about 10⁻⁴ of the front (9·10⁻⁵ for `capped_two_step_quarter`). Settled fronts in the runs have fuel/front 0.038–0.066, where the bound is 88–150 times the front.
  - The random runs give 3 pairs with the sign hypotheses and none covered. Chains, preheating and the Riccati growth of the fuel are untouched.
- **Stage 10 limits** (README §14.4).
  - The shield E ≥ q is a hypothesis. With the observed q, 15 of the 29 multi-step tip phases are shielded, alternating with unshielded ones in runs A, C and D; the μ = 1/4 instance applies to 11 phases and 9 pairs.
  - Coverage of pairs does not grow: all pairs covered by Stage 10 were covered by Stage 9 (24 of 29). The bounds are sharper there: 2.3–6.6 times the observed new tip, against 125–1,450 times for Stage 9.
  - The μ = 1/4 pair bound is below the old front only when u₁/v₁ ≲ 0.009; the later pairs have 0.022–0.026 (bound 2.3–2.8 v₁, observed 0.42–0.45 v₁).
  - The mechanism of the alternation (a shielded step drains the shield of the next step; the wake it leaves shields the step after) is a numerical observation, not proved.
- **Stage 11 limits** (README §15.4).
  - No bound on the negative exposure is proved. On settled fronts the older wake starts at 0.5–0.6 R₀, outside the ranges of Stages 8–10. The Stage 10 shield is a transient in long chains: 6 of 214 tip phases, all in the first five phases after a boundary older wake.
  - Numerics only: for power-law fuel f_k ∝ (k + 1)^{−p} (in H^α, in no H^s with s > α), the front-to-fuel ratio grows about linearly up to 300 sites, the preheat part of the exposure keeps growing, and for p < 1 the critical norm grows (p = 0.6: 0.31 to 0.55 between sites 57 and 294). No blow-up appeared; the linear-growth extrapolation is not proved.
  - The bound of `site_exposure_bound` at flips is 1.03–1.31 times the new tip on 40-site chains, and up to 2.45 times it on 300-site power-law chains.
- **Mark's barrier branches** (reviewed in `reviews/2026-12-10-barrier-branches.md`, not merged into this branch at the time of writing). `research/R003-nonnegative-barrier` (Codex), `research/R003-nonnegative-barrier-dot` and `research/R003-strict-negative-valleys-dot` all rebuilt here with clean full audits (451 and 497 theorem declarations). Both barrier branches declare `Obukhov.barrier_global`, so only one can be imported as is; the Codex branch also edits `Obukhov/KZ.lean` and README headings. The dot barrier entered this branch with Mark's chain on 2026-12-11. The Codex branch was not merged and stays an independent check.
- **Mark's terminal-trace chain** (reviewed in `reviews/2026-12-11-terminal-chain.md`, merged into this branch on 2026-12-11 at `81424bb`). 35 commits from `a74469d` to `6af7139` on `research/R003-relative-terminal-tail-dot`, built on Stage 10 and on the dot barrier and valleys, without Stage 11.
  - Rebuilt here at `6af7139`: 2684 jobs, full audit passed for 1734 theorem declarations. With Stage 11's `Obukhov/Tail.lean` added, the build also passes (2685 jobs, no name clashes; build only). GitHub Actions passed there (run 48697946904, audit 1734 theorem declarations).
  - CI was red from `eb34b25` to `038f4cd` because `Obukhov/OlderPlateauEnergy.lean` had not been committed; `6af7139` adds it.
  - The chain narrows a breakdown to one scenario: a terminal coordinate trace unbounded above, with remote sign flips arbitrarily late. `extend_of_bounded_positive_terminal_trace` shows that a bound on the positive part of the trace would give continuation. No such bound is proved for arbitrary critical data.
  - Mark chose on 2026-12-11 to merge the whole chain. Conflicts were only in appended lists and text, and both sides were kept.
  - The chain also added five audit scripts at the repository root (`AngularFrontAudit.lean`, `ColdCounterexampleAudit.lean`, `ColdPreheatAudit.lean`, `TerminalReturnAudit.lean`, `TerminalThermalAudit.lean`). They are kept as committed.
- **Stage 4 numerics** (`numerics/frontsize.py`). Fronts forget their initial size. Front amplitude / Riccati-grown fuel stays at 85–160. This is evidence for the refined lemma only (README §8).
- **Stage 3 rate.** The Lean theorem gives inflation ≳ √L for unit-norm data. The e^{0.3L} rate is numerical only. Upgrading it needs control of the front region, which is the same missing lemma.
- **Novelty.** The result is not in the sources checked (listed in the README), but the proof is elementary. No expert has reviewed it.
- **Representation of H^α.** In Lean, H^α is represented through the explicit ℓ² isometry (`Hnorm2_eq`), not as a separate Mathlib Sobolev space.

## Recommended next steps

The items below were written before README §17. Item 0 (Review of 2026-12-11) is superseded by `extend_critical`. Item 5 is now the main next step, together with expert review of `notes/AstraGlobalSketch.md`.

0. (Review of 2026-12-11) Rule out a terminal trace that is unbounded above. It suffices to prove sup_k max(v_k, 0) < ∞ for every critical solution on a finite maximal interval (`extend_of_bounded_positive_terminal_trace` on Mark's chain).
   - Combine Stage 11's forward tail bound (negative exposure) with the chain's backward return budget (positive exposure).
   - Mark's call: move the five root-level audit scripts under this project's `scripts/`, or drop them.
0. (Stage 11) Close the gaps of README §15.4.
   - For each finite T, bound ∫₀ᵀ (Z_j)⁻ uniformly in j for power-law data: the front passes only finitely many sites before T, so the far sites only see preheating; the difficulty is the growth of the preheat exposure of the sites the front does pass.
   - Bound the tip and ignition parts of the exposure on unshielded settled fronts (older wake 0.5–0.6 R₀), where the angle loss L ≈ 0.3–0.5 enters.
   - Test the linear growth of the front-to-fuel ratio on longer chains, and look for a scaling argument (front arrival time against the Riccati time of the fuel).
   - Barrier proofs: done on 2026-12-11. The dot barrier came in with Mark's chain, and the Codex barrier stays on its branch as an independent check.
0. (Stage 10) Close the gaps of README §14.4.
   - Derive the shield: a lower bound, over two steps, for the wake left by a shielded step, which shields the step after next. Its decay rate is the small site behind it, refilled at rate μ·(wake)² and drained by the large site two behind, so an induction along the comb of alternating large and small sites is needed.
   - Contraction: the μ = 1/4 pair bound needs about a factor 3 to fall below the old front in the later pairs. The losses are the constant 53.5 against the observed 18 (choice of q = 3V/4, r = 1/5) and the factor 1/√μ = 2 of `pair_energy` against the observed new/V ≈ 1.
   - Then iterate along chains with preheated fuel, and treat the initial transient.
0. (Stage 9) Close the gaps of README §13.4.
   - Prove the cap a priori in more cases: a drain estimate for the older wake that uses the decay of the tip together with the site behind it, or a shielded form of `capped_then_any`.
   - Cover the initial transient (both phases with caps ≥ 0.29).
   - Sharpen the constants (factor 11, exponent 16/3 against π) towards the settled fuel/front ratio of about 0.04; π < 3.15 alone would give 11e^{4.2} ≈ 7.3·10².
   - Then iterate along chains (preheated fuel, blocked exposure).
0. (Stage 8; the cap of Stage 9 replaces the refill bound) Close the gaps of README §12.5.
   - Cover moderately blocked pairs: a third case, or a sharper refill bound than D ≤ D₀ + μR₀ ln(V/v).
   - Bring the fuel constant down from e^{Ξ/√μ} towards e^{π/(2√μ)}.
   - Iterate the two-step bound along a chain, which needs control of the preheating of the fuel by blocked phases.
0. (Stage 7; partly done in Stage 8, README §12) Prove the two-step contraction of README §11.3: ln(v_{n+2}/f_{n+2}) ≤ max(γ ln(v_n/f_n), C) with γ < 1.
   - Tools: `wake_le` (a blocked step leaves a small wake), `step_cap` and `pair_energy` (a blocked step gains at most 1/√μ), and `ignition_growth` (an unblocked step collapses).
   - The missing piece is a bound on the older-wake integral of the step after a blocked one: its duration is not bounded a priori, and the wake can refill.
   - A second target is a rigorous version of the stall at interior sites, where the exposure grows like log t.
0. (Stage 6; answered negatively in Stage 7 by `exposure_unbounded`) Bound the older-wake integral ∫ (Z_{k−1})⁺ over a tip phase, for example through an angle or energy argument for the three sites behind the tip. With the forward-leak term, this would turn `front_growth` into "front ≤ e^{π/√μ + C} × fuel ahead". The remaining difficulty is then the Riccati growth of the fuel inside long runs (README §10.4).
0. (Stage 5, partly done in Stage 6) Prove the one-step flip lemma of README §9.3: if front amplitude/fuel ≥ K at a flip, the tail energy loses at least 1 − μ + δ before the next flip. With the exact identity G² = (1 − D)/μ (Lean flux identity) this bounds the front, which is the sharpened front lemma.
1. (Stages 2–3) The missing lemma: front amplitude ≲ C × local fuel, including its Riccati growth (README §6.3). It would give global regularity by a divergent crossing-time sum, and the same control would upgrade `run_inflation` from √L to e^{cL} (README §7). Stage 4 numerics support the refined form "front amplitude ≤ κ × Riccati-grown fuel, κ = O(10²)". A next step is to look for a comparison or Lyapunov argument for the front profile in the moving frame.
1. Runs whose length grows slowly with position. The tower-type constant C_L suggests a log-type growth condition might still close.
2. A Lyapunov functional adapted to the travelling front seen in the numerics.
3. The c_0 version of the question. A global c_0 theory would imply the H^α result.
4. Formalize Kiselev–Zlatoš Theorem 1.2 (s > α) as an infrastructure benchmark.
5. After a stronger statement exists, contact Cheskidov, Dai or Palasek.

## Repository notes

- **Merge state.** `main` (including R002, merged as PR #2) was merged into this branch at `92ab08a`. The `RESEARCH_INDEX.md` conflict was resolved by keeping both the R002 and R003 sections.
- **Cache entries.** `verification.json` `cache_sources` must list the modules that import Mathlib directly. Otherwise `lake exe cache get` fetches nothing, and CI rebuilds Mathlib and times out.
