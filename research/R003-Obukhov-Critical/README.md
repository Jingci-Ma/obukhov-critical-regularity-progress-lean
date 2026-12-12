# R003 — Critical-space regularity for the inviscid Obukhov dyadic model

Research thread, 2026-12-10. Lean 4.24.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
Lean sources are in [`Obukhov/`](Obukhov/) and numerics scripts in [`numerics/`](numerics/). The verification log is in [`verification/`](verification/).
The problem was selected by a literature survey of Lean-formalizable open problems, kept in the project's working files.

**How to read this file.** §17 states the current result. Sections 1–16 are the research record written before it, on 2026-12-10 and 2026-12-11, and are kept as written. Where they say that the question "is open" or "is still open", or list what is "still missing" for the general case, they describe the state before §17.

## 0. Bottom line

- **Update 2026-12-11: Lean-verified global well-posedness for all critical data (§17).** Kiselev and Zlatoš (2005) asked whether data in the critical space H^α (H^1 in their normalization) give global solutions. The files `Obukhov/Astra*.lean` prove in Lean that every H^α datum, for every λ > 1 and α > 0, has a unique global Kiselev–Zlatoš solution (`Obukhov.Astra.KZ_critical`). This is a Lean-verified proof of a statement matching the KZ05 critical question; it has not yet been reviewed by experts. The bullets below describe the earlier results.
- **Main global result (merged 2026-12-11, section "Stage 10 independent extension").** If the datum has nonnegative coordinates arbitrarily far out (for every N there is a K ≥ N with Z_K(0) ≥ 0), the solution exists for all t ≥ 0 and is unique (`barrier_global`, `barrier_global_unique`; in the original variables `obukhov_KZ_global_nonneg_shells`). It contains the existence and uniqueness part of the Stage 1 result below, but not its norm bound. So a finite-time breakdown, if there is one, must start from a datum whose coordinates are all negative from some shell on. The repository's front README lists the current results; the rest of this section is the Stage 1 summary of 2026-12-10.
- **Stage 1 partial result, machine-checked.**
  - **Statement.** If every run of consecutive negative coordinates of the initial datum has length at most L, then the H^α solution exists for all time. It is unique. Its H^α norm obeys an explicit bound.
  - **Scope.** It holds for every λ > 1 and α > 0 (λ^α ≥ 1 in the Lean statement).
  - **Special cases.** Nonnegative data (L = 0), data with finitely many negative coordinates, and data with no two adjacent negative coordinates (L = 1).
  - **Sign convention.** Signs are those of Cheskidov–Dai–Palasek. Kiselev–Zlatoš use u_j = −X_{j+1}: the opposite sign, with shells numbered from 0. In their convention, read "positive" for "negative".
- **Consequence at Stage 1 (before §17).** A finite-time blow-up from H^α data, if one exists, must start from data with arbitrarily long runs of negative coordinates. In particular it needs infinitely many negative coordinates. The nonnegative-shell result above sharpens this: the negative coordinates must fill a whole tail.
- **Lean status at Stage 1** (historical record of 2026-12-10; the project has grown since, and the repository's front README gives the current state). 7 files, about 1,150 lines.
  - `lake --wfail build` is clean (2543 jobs).
  - There is no `sorry`, `admit` or `axiom`.
  - Every audited theorem (128, including private and generated lemmas) depends only on `propext`, `Classical.choice` and `Quot.sound`.
  - The log is in `verification/`.
- **Novelty of the Stage 1 result.** The argument is elementary: a coordinatewise integrating factor, induction along runs, and the ℓ² identity. Claude did not find the statement in Kiselev–Zlatoš (2005), Cheskidov–Dai–Palasek (2026) or the dyadic survey (2022/23); no wider search was made.
- **Numerics** (evidence only, not proof).
  - For ℓ² data with long negative runs, a cascade front forms. It travels to higher shells at finite speed with roughly bounded amplitude.
  - No run showed finite-time blow-up. The tested data were power-law negative tails, k^(−0.6), k^(−1), k^(−1.5), and k^(−0.4), which is not even in ℓ².
  - These runs predate §17 and are consistent with the global well-posedness proved there.

## 1. The problem

- **Model.** Cheskidov–Dai–Palasek (CDP) equation (85) with N_n = λ^n:

    X_n' = N_n^α X_{n+1}² − N_{n−1}^α X_{n−1} X_n,  n ≥ 1,  X_0 = 0.

- **Relation to Kiselev–Zlatoš (KZ05).** With α = 1 and u_j = −X_{j+1} (KZ05 number shells from 0), this is exactly the Obukhov model of Kiselev–Zlatoš, IMRN 2005, arXiv:math/0507129. For general α, take their λ to be λ^α.
  - KZ05 proved global regularity for data in H^s with s > α.
  - CDP26 (arXiv:2609.26790, Cor. 1.8) proved blow-up from data in every H^r with r < α.
  - CDP26 Remark 1.9(iv) states: "Whether blow-up can occur from data in the marginal space H^α, originally asked in [KZ05], remains open."
- **Stage 0 re-check (December 2026).** No resolution found.
  - S. Looi (Caltech, Princeton seminar, 2 April 2026) announced global regularity for the *viscous* Obukhov model in the critical space. That talk's critical space is the viscous scaling space, and CDP still list the inviscid H^α question as open in September 2026, after the talk. I found no paper.
  - Recent papers by Palasek (arXiv:2605.13827) and CDP26 do not address the inviscid H^α endpoint.

### 1.1 Reduction to an ODE on ℓ² (formalized: `Xrhs_rescale`, `obukhov_global`)

Put Z_n = N_n^α X_n and μ = λ^{−2α} ∈ (0,1). Then

  Z_n' = μ Z_{n+1}² − Z_{n−1} Z_n,  Z_0 = 0,  ‖X‖_{H^α} = ‖Z‖_{ℓ²}.

Shells are numbered from 1 here, as in CDP, so Z_0 = 0 is the fixed boundary value. The Lean code numbers shells from 0, as KZ05 does: Lean's `z k` is Z_{k+1} here. In Lean's numbering, Z_0 is the first evolving shell and the fixed zero is Z_{−1} (`prev z 0 = 0`). Later sections that speak of site 0 as an evolving site use Lean's numbering.

The frequencies drop out. The open question becomes: does every Z(0) ∈ ℓ² give a solution for all time?

The vector field F_μ maps ℓ² to ℓ² and is locally Lipschitz there (`norm_F_le`, `F_lip`).

### 1.2 Basic identities (formalized)

- **Critical-norm identity** (`inner_F`). ⟨Z, F_μ Z⟩ = (μ − 1) Σ_k Z_k Z_{k+1}². So d/dt ‖Z‖² = −2(1−μ) Σ Z_k Z_{k+1}².
- **Coordinatewise comparison** (`coord_le`). With y = −Z_k, we have y' ≤ (−Z_{k−1}) y exactly, so

    −Z_k(t) ≤ −Z_k(0) · exp(∫₀ᵗ −Z_{k−1}).

  Two consequences:
  - **Sign preservation** (`coord_nonneg`): nonnegative coordinates stay nonnegative. This is KZ05 Prop. 2.2 in their sign convention.
  - **Negative coordinates grow only through a negative left neighbour.**

## 2. Main result

**Theorem** (`global_existence`, `unique`, `obukhov_global`; in Kiselev–Zlatoš form `obukhov_KZ_global`).
- **Hypotheses.** 0 ≤ μ ≤ 1, Z(0) ∈ ℓ², and `NegRunBound Z(0) L`: every maximal run of consecutive negative coordinates has length ≤ L.
- **Conclusion.** For every T ≥ 0 there is a C¹ map Z : [0,T] → ℓ² solving Z' = F_μ(Z), with Z(0) given, and

    ‖Z(t)‖ ≤ ‖Z(0)‖ · exp(Λ T),  where Λ = C_L, C_0 = 0, C_{j+1} = ‖Z(0)‖ e^{T C_j}.

- **Uniqueness.** ℓ²-valued solutions on [0,T] are unique.
- **Original variables.** In the X variables, X_k(t) = Z_k(t)/λ^{α(k+1)} lies in C¹([0,T]; H^α). It satisfies every equation coordinatewise, and its H^α norm equals ‖Z(t)‖ (`obukhov_global`).

**Proof outline.**
1. **Bound along runs** (`run_bound`). Induct on the distance to the nearest nonnegative coordinate on the left, which is at most L. Each step uses `coord_le`, with the neighbour already bounded by C_j. This gives −Z_k(t) ≤ C_L for all k and all t ≤ T.
2. **Norm growth** (`l2_bound`). The critical-norm identity gives d/dt ‖Z‖² ≤ 2 C_L ‖Z‖². Integrate.
3. **Existence without a continuation argument.**
   - Solve the radially cut-off system Z' = F_μ(cut_R Z) by Picard–Lindelöf on [0,T] (`exists_cut_sol`).
   - Because F_μ is quadratic, F_μ(cut_R Z) = c(Z)² F_μ(Z) with 0 < c ≤ 1. So the cut-off system is a time change of the true one, and steps 1–2 hold for it verbatim.
   - Choose R above the bound from step 2. Then the cut-off is inactive and the solution is a true solution.
   - The radial cut-off is 2-Lipschitz (`cut_lipschitz`).
4. **Uniqueness** from Mathlib's `ODE_solution_unique_of_mem_Icc_right`, using the Lipschitz bound of F on a ball.

**Global solutions and the Kiselev–Zlatoš notion (formalized in `Obukhov/KZ.lean`).**
- `global_solution`, `global_unique`: the solutions on each [0,T] patch to one solution on [0,∞), which is unique.
- `KZSol`: the Kiselev–Zlatoš notion of solution on [0,T]. It requires X ∈ C([0,T]; H^α), with H^α represented through its isometry X_k ↦ λ^{α(k+1)} X_k onto ℓ² (`Hnorm2_eq`), and every coordinate satisfying its Obukhov equation.
- `kz_iff`: a `KZSol` is exactly an ℓ²-valued C¹ solution of Z' = F_μ Z after the change of variables. The nontrivial direction goes through the integral equation: coordinatewise derivatives plus continuity in ℓ² give a derivative in ℓ².
- `obukhov_KZ_global`: for H^α data with bounded negative runs there is a global Kiselev–Zlatoš solution, and any other global Kiselev–Zlatoš solution with the same data coincides with it for all t ≥ 0.

Nothing in the chain from the original model to the theorem is left as an informal step.

## 3. Numerical exploration (evidence, not proof)

Scripts: `numerics/obuk.py` (RK45 Galerkin truncation, energy Σμ^k Z_k² conserved to about 1e−10), `front.py`, `prof.py` and `runs.py`. All runs use μ = 1/4 (λ = 2, α = 1).

| Experiment | Observation |
|---|---|
| Constant data Z_k = −1 (Besov, outside ℓ²) | Blow-up at t ≈ 1.333 = 1/((1−μ)·1) for every truncation, matching the Riccati mechanism of CDP26 Rem. 1.9(iv). This validates the code. |
| Z_k = −k^(−0.6), K = 20…600 | ‖Z‖ peaks near 106 at t ≈ 2.4, independent of K. A front then moves upward: shell 41 at t = 6, 124 at t = 18, 292 at t = 36, 527 at t = 54. The amplitude grows slowly (about 20 to 60) and ‖Z‖ stays below about 70 until t ≈ 54, when the front reaches the truncation edge at K = 600. No finite-time blow-up. |
| Z_k = −k^(−1), −k^(−1.5) | The front amplitude stays about 150–230 × the local "fuel" |Z_k(0)|. Its speed decreases as the fuel thins, and ‖Z‖ decays. |
| Z_k = −k^(−0.4) (not in ℓ²) | Same behaviour: no blow-up up to t = 30. |
| Runs of length L of −1/(1+k/40), separated by zeros | For L = 1, sup of the negative parts stays exactly 1, as the theorem predicts (it is nonincreasing). The peak of ‖Z‖ grows quickly with L: 4.2, 9.4, 17, 67, 645 and 1309 for L = 1, 2, 4, 8, 12 and 16. This matches the explicit bound's dependence on L. |

**Heuristic reading.**
- Blow-up needs a front whose amplitude A grows. Its speed is proportional to A, and it must reach infinitely high shells in finite time.
- A front feeds on negative coordinates ahead of it. ℓ² "fuel" decays, so in these runs the front never accelerated enough.
- **Conjecture, numerical evidence only:** every ℓ² datum gives a global solution, and perhaps every c_0 datum does too. Proving it needs control of long negative runs, exactly where the Lean theorem stops.

## 4. Where Stage 1 left the question, and next steps (record before §17)

- **Equivalent criterion.** By the critical-norm identity, ‖Z(t)‖² ≤ ‖Z(0)‖² exp(2(1−μ)∫₀ᵗ sup_k Z_k⁻). So blow-up at T forces ∫₀ᵀ sup_k Z_k⁻ = ∞. Since low coordinates are controlled by the conserved energy (|Z_k| ≤ μ^{−k/2} √E), the divergence must come from arbitrarily high shells.
- **Natural next targets** (none attempted to completion yet):
  1. Runs of length growing slowly with position (L(k) → ∞ slowly). The tower-type constants C_L suggest a log-type growth condition might still close.
  2. A Lyapunov functional that captures the front: a weighted sum over runs.
  3. The c_0 version of the question.
  4. Formalize KZ05's s > α theorem as a benchmark of the infrastructure.
- **Who to contact once a stronger statement exists:** A. Cheskidov, M. Dai, S. Palasek (CDP26); A. Kiselev, A. Zlatoš (KZ05).

## 5. Verification record

*Stage 1 record (2026-12-10). Later stages report their own figures below, and the GitHub Actions runs of the repository are the current record.*

- **Build.** `lake --wfail build` succeeded with 2544 jobs, after deleting the Obukhov build outputs. Lean 4.24.0, Mathlib `f897ebcf…`. The cloud container built Mathlib from source, because the cache host is blocked.
- **Axioms.** `scripts/AuditAxioms.lean` checks every declaration in the `Obukhov` modules, including private and generated ones, and 28 required core theorems. It passed for 128 theorem declarations, all within [propext, Classical.choice, Quot.sound]. See `verification/2026-12-10-cloud-container.log`. The full `scripts/verify.py` pipeline is pending in GitHub Actions.
- **Correspondence check.**
  - `Xrhs` with ρ = λ^α is CDP (85) with Lean index k standing for shell k+1, and the k = 0 term handles X_0 = 0. With α = 1 and Lean's x = −u, it is KZ05 (1.3) index for index, since Lean numbers shells from 0 as KZ05 do. In the shell numbering of CDP this reads u_j = −X_{j+1}.
  - `Hnorm2` is CDP's H^α norm (their indices start at 1).
  - `NegRunBound` encodes "maximal negative runs have length ≤ L", counting the fixed zero shell as nonnegative.
  - All hypotheses appear in the theorem statements; nothing is assumed silently.

## 6. Stage 2 (2026-12-10): attacking the general case

Task: try to settle the case left open above, data with arbitrarily long negative runs.
**Outcome: the general question is still open.** This stage adds one machine-checked
exclusion result and one numerical finding. File counts after this stage: 8 Lean files,
`lake --wfail build` 2545 jobs, audit 148 theorem declarations (33 required), log
`verification/2026-12-10-cloud-container-selfsimilar.log`.

### 6.1 No self-similar blow-up from critical data (Lean: `Obukhov/SelfSimilar.lean`)

- **Symmetries.** On the two-sided lattice k ∈ ℤ, Z_k' = μ Z_{k+1}² − Z_{k−1} Z_k is invariant under
  Z_k(t) ↦ c Z_{k+m}(c t) for every c > 0 and m ∈ ℤ. A self-similar blow-up at time T is
  therefore Z_k(t) = g(b^k (T−t)) / (T−t) for some ratio b > 1 (b is not forced to equal λ^α).
- **Profile equation.** With f(y) = g(y)/y this is the pantograph equation
  f'(y) = b⁻¹ f(y/b) f(y) − μ b² f(by)² on y > 0.
- **Theorem `liouville`** (any b > 1, 0 ≤ μ ≤ 1). If y f(y) → 0 as y → ∞, then f ≡ 0 on (0, ∞).
  - Proof: with g = y f, z² f'(z) = g(z/b) g(z) − μ g(bz)². Once |g| ≤ 1/4 far out, a
    monotonicity argument for f ± C/z (`tail_bound`) halves the bound on [Y, ∞) at each step,
    so g = 0 there. Then f' = b⁻¹ f(y/b) f on [Y/b, Y] is linear, and ODE uniqueness
    (`back_step`, via Mathlib's `ODE_solution_unique_of_mem_Icc_left`) pushes f = 0 down to every y > 0.
- **Theorem `no_selfSimilar`.** A self-similar lattice solution whose modes k ≥ K tend to 0
  uniformly over one self-similar period [t0, T − (T−t0)/b] vanishes for all t < T.
  Uniform tails over a compact time interval hold for any solution in C([t0,t1]; ℓ²), and even in C([t0,t1]; c_0).
- **Sharpness, `besov_selfSimilar`.** Z_k(t) = −1/((1−μ)(T−t)) (g ≡ −1/(1−μ)) is an exact
  self-similar blow-up for every b. It is the Besov-type blow-up of CDP26 and has a non-vanishing tail, so the tail hypothesis cannot be dropped.
- **Scope.** This excludes *exact* self-similar blow-up (on ℤ, any ratio b). It does not
  exclude discretely self-similar profiles with other time dependence, approximately
  self-similar blow-up, or blow-up on ℕ that is not modelled by a ℤ profile.

### 6.2 Numerics: one long negative run inflates the critical norm enormously (evidence only)

`numerics/singlerun.py`, `numerics/singlerun2.py` (output `numerics/singlerun2.out`):
datum Z_k = −L^{−1/2} on L consecutive shells, ‖Z0‖ = 1, μ = 1/4. Shells above the
run stay exactly 0, so the finite system is an exact solution of the infinite one
(only time-stepping error; DOP853 at rtol 1e-8 and 1e-11 agree to 3 digits).

| L | 8 | 16 | 24 | 32 | 48 | 64 |
|---|---|---|---|---|---|---|
| max_t ‖Z(t)‖ | 9.2 | 151 | 1.6e3 | 1.9e4 | 1.4e6 | 6.2e7 |
| t_peak / √L | 1.540 | 1.350 | 1.335 | 1.3335 | 1.3333 | 1.3333 |

- The peak grows like e^{≈0.3 L} and occurs at the Riccati time 1/((1−μ)a) = (4/3)√L of the
  constant-amplitude (Besov) problem, a = L^{−1/2}. The peak sits at the top of the run. The solution is global, as the Lean theorem guarantees.
- **Consequence (numerical).** There is no bound sup_t ‖Z(t)‖ ≤ Φ(‖Z(0)‖) depending on the
  critical norm alone. A proof of global regularity in H^α must use more of the profile
  than its norm. It cannot be a pure a-priori estimate in H^α.
- **Why this alone does not give blow-up.** By scaling, a run with norm ε and length L peaks at
  time ≈ (4/3)√L/ε. To make infinitely many runs peak before a fixed T one needs amplitudes
  a_j ≳ 1/T, hence Σ a_j² L_j = ∞: not in ℓ². Blow-up would need runs to ignite one another
  (a giant negative value at the top of one run drives the next shell through −Z_{k−1}Z_k).
  The earlier front experiments (§3) found fronts whose amplitude settles at a bounded multiple of the local fuel.

### 6.3 Heuristic picture after Stage 2 (not proved)

- By time T only finitely many runs have amplitude ≳ 1/T, so only they undergo Riccati growth.
  Beyond them, a blow-up front must cross infinitely many shells of nearly unchanged, decaying fuel.
- If front amplitude stayed ≤ C × (local fuel, including its Riccati growth), the front speed
  would be ∝ fuel, the crossing time Σ 1/a_k would diverge, and there would be no blow-up.
  **This "front amplitude ≲ fuel" estimate is the missing lemma.** It is not proved and is the main recommended next target.

## 7. Stage 3 (2026-12-10): rigorous norm inflation (Lean: `Obukhov/Inflation.lean`)

**Outcome.** The general question is still open. The "no H^α bound in terms of the norm alone" statement of §6.2 is
now a theorem, with a polynomial (not exponential) rate. After this stage: 9 Lean files,
`lake --wfail build` 2546 jobs, audit 185 theorem declarations (37 required), log
`verification/2026-12-10-cloud-container-inflation.log`.

- **`run_inflation`.** Let 0 ≤ μ < 1 and a > 0. Take a solution in ℓ² whose datum equals −a on L ≥ 1 consecutive shells (other shells arbitrary).
  If ‖Z(t)‖ ≤ M for all 0 ≤ t < 1/((1−μ)a), then (1−μ) a (L − 2) < 187 M.
  - Proof idea: U_k = Z_k + w(t) measures the deviation from the Riccati (Besov) solution, where w(t) = a/(1 − (1−μ)at).
    It satisfies U_k' = μ(Z_{k+1} − w)U_{k+1} − Z_{k−1}U_k + w U_{k−1}.
  - While w ≤ 4M, the weighted energy Q = Σ_run e^{2 dist(k, run ends)} U_k² obeys Q' ≤ 187 M Q + 4400 M³, and Q(0) = 0.
  - By Gronwall, the middle of the run still follows w when w reaches 4M. That contradicts |Z_k| ≤ M unless M ≳ (1−μ)aL.
- **`unbounded_inflation`.** For every M there is a datum with ‖Z0‖ ≤ 1: one run of N² shells equal to −1/N.
  Its solution exists for all time (by `global_solution`), and every solution from it has ‖Z(t)‖ > M at some t ≥ 0.
  So **no bound sup_t ‖Z(t)‖ ≤ Φ(‖Z(0)‖) exists in the critical space**.
- **Rate.** The proof gives inflation ≳ (1−μ)√L/187 for unit-norm data. The numerics in §6.2 show e^{≈0.3L}.
  The gap comes from bounding the transport coefficient by the global M instead of the local w(t).
  Closing it would require controlling the region swept by the front from the lower end of the run. That is essentially the
  front-amplitude-vs-fuel lemma of §6.3, so the e^{cL} rate and the missing lemma are now one problem.
- **Not new in kind.** Norm inflation in critical spaces is a familiar phenomenon. The statement here is specific
  to this model and, as far as I checked (sources in §0), not stated in the literature. It does not decide global regularity in either direction.

## 8. Stage 4 (2026-12-10): numerical test of the front lemma (evidence only)

`numerics/frontsize.py`, output `numerics/frontsize.out`. Here μ = 1/4, the fuel is Z0_k = −k^{−p} (p = 0.6 and 0.75, K = 400 shells),
and the first 20 shells are multiplied by A = 1 or 1000. Integration uses LSODA with rtol 1e-8.

- **The front forgets its initial size.** By t ≈ 12 the front position and amplitude are nearly the same for A = 1 and A = 1000:
  for p = 0.6, k = 81 vs 86 at t = 12, and both reach 389 at t = 44.
- **Amplitude relative to the initial fuel is not bounded.** |Z_front|/a_k grows from about 180 to about 2000 (p = 0.6), because the fuel ahead
  has already grown by its own Riccati dynamics.
- **Amplitude relative to the Riccati-grown fuel stays bounded.** The Riccati-grown fuel is a_k/(1 − (1−μ)a_k t).
  Relative to it, the ratio stays between 85 and 160 at all sampled times, for both p and both A.
- **Arrival time.** The front reaches shell k at a time t = θ·T_R(k), with T_R(k) = 1/((1−μ)a_k) and θ increasing slowly
  (0.42 to 0.92 for p = 0.6, 0.33 to 0.76 for p = 0.75). So the front does not outrun the local Riccati clock.
- **Refined conjecture (not proved).** Front amplitude ≤ κ × (Riccati-grown local fuel), with κ = O(10²).
  For ℓ² data a_k → 0, so at a fixed time T the Riccati factor is close to 1 for all large k. Front speed ∝ amplitude would then
  make the time to cross shells K..∞ at least c Σ_{k≥K} 1/a_k = ∞. That excludes blow-up, so the conjecture implies global regularity.
- **Caveats.** Six sample times per run. The ratio fluctuates by a factor of about 2. At p = 0.6 the front reaches the truncation edge near t = 48.
  This is evidence about a few data families, not a proof.

## 9. Stage 5 (2026-12-10): a Lyapunov functional from the initial sign pattern (Lean: `Obukhov/Lyapunov.lean`)

**Outcome.** The general question is still open. This stage adds a monotone quantity that strengthens the main theorem to a
time-uniform bound, localizes where any blow-up could happen, and gives an exact energy bookkeeping for fronts.
After this stage: 10 Lean files, `lake --wfail build` 2547 jobs, audit 244 theorem declarations (47 required),
log `verification/2026-12-10-cloud-container-lyapunov.log`.

### 9.1 The functional

- **Weights.** Let r_k be the length of the run of initially negative coordinates that ends just before k (`runLen`), and set β_k = μ^{r_k} (`wt`).
  Then β_{k+1} = μ β_k if Z_k(0) < 0, and β_{k+1} = 1 if Z_k(0) ≥ 0.
- **Identity (`inner_wmul_F`).** For any bounded weights, d/dt Σ β_k Z_k² = 2 Σ_k (μ β_k − β_{k+1}) Z_k Z_{k+1}².
- **Theorem `lyap_le`.** B(t) = Σ_k β_k Z_k(t)² is nonincreasing along every solution, for any data in ℓ² and 0 ≤ μ ≤ 1.
  - On initially negative sites the coefficient μβ_k − β_{k+1} is exactly 0.
  - On initially nonnegative sites it is μβ_k − 1 ≤ 0, and those sites stay nonnegative (sign preservation, already in Lean).

### 9.2 Consequences (all in Lean)

- **`uniform_bound`, `obukhov_uniform`.** If the negative runs of the datum have length ≤ L, then
  **‖Z(t)‖ ≤ μ^{−L/2} ‖Z(0)‖ for all t ≥ 0**.
  This strengthens the Stage 1 bound ‖Z0‖ e^{C_L T}, which grew in time with a tower-type C_L, to a time-independent single exponential in L.
- **Single runs, bracketed.** With `run_inflation` (§7): for a unit-norm run of length L, (1−μ)(L−2)/(187√L) < sup_t ‖Z(t)‖ ≤ μ^{−L/2}.
  The numerics (§6.2) give e^{≈0.3L} at μ = 1/4, against the upper bound e^{0.69L}.
- **`site_bound`, `finset_bound` (arbitrary data, any interval of existence).** For every k: μ^{r_k} Z_k(t)² ≤ ‖Z(0)‖².
  The critical norm carried by the sites with r_k ≤ R stays ≤ μ^{−R/2} ‖Z(0)‖.
  So a blow-up, if any, must put its norm on sites ever deeper inside initial negative runs (r_k → ∞). This quantifies "blow-up needs arbitrarily long runs".
- **`inner_tail_F`, `tail_energy_deriv`, `tail_energy_le`.** For j ≥ 1 the tail energy T_j = Σ_{k≥j} μ^{k−j} Z_k² satisfies
  d/dt T_j = −2 Z_{j−1} Z_j². In particular it is nonincreasing once Z_{j−1} ≥ 0.

### 9.3 The front in the moving frame (numerics, evidence only)

`numerics/flipenergy.py`, output `numerics/flipenergy.out`; μ = 1/4, fuel −k^{−0.6}, initial block A = 1 or 1000.

- **Bookkeeping.** Let τ_i be the time at which initially negative site i flips sign.
  - On [τ_i, τ_{i+1}] the tail energy T_{i+1} loses the fraction D_i = ∫ 2 Z_i Z_{i+1}² dt / T_{i+1}(τ_i) (exact by the flux identity).
  - At τ_{i+1}, Z_{i+1} = 0, so T_{i+2}(τ_{i+1}) = T_{i+1}(τ_{i+1})/μ.
  - Hence the tail amplitude changes by **G_i = √((1 − D_i)/μ)** per flip. The front can grow only if D_i < 1 − μ.
- **Observed.** After the first few flips, D_i = 0.748 ± 0.001 for both A, against the threshold 1 − μ = 0.75. G_i = 1.003, and A/f (amplitude over Riccati-grown fuel) ≈ 150–161.
  D_i correlates with log(A/f) (0.92 and 0.72). The front sits at the marginal loss rate: larger A/f means more loss, smaller A/f means less.
  The first flip after the 1000× block is not resolved by the 0.002 time grid (it gives D > 1). It is excluded.
- **Mechanism (heuristic).** The wake site Z_i starts at 0 at τ_i and is fed by μ Z_{i+1}². The tip phase lasts about ln(A/f)/A,
  so the loss ∫ 2 Z_i Z_{i+1}² is of order μ A² ln²(A/f). Fronts much larger than their fuel therefore lose more than the critical fraction 1 − μ.
- **What a proof now needs (the front lemma, sharpened).** A one-step estimate: if A/f ≥ K at a flip, then D_i ≥ 1 − μ + δ.
  With the exact identity G_i² = (1 − D_i)/μ, this would keep A/f bounded along the front. Together with the crossing-time argument of §6.3, it would give global regularity.
  This estimate is **not proved**. It needs lower bounds on the wake and the tip between two flips.

### 9.4 Literature note

The weighted functional and its consequences were not found in Kiselev–Zlatoš (math/0507129), Cheskidov–Dai–Palasek (2609.26790),
Palasek (2605.13827) or the dyadic survey (2209.10203). A web search on 2026-12-10 surfaced no other source for it.
Barbato–Morandin, "Positive and non-positive solutions for an inviscid dyadic model" (arXiv:1201.2693), treats a different dyadic model and was not checked in detail.
The proof is elementary, so it may be known to experts.

## 10. Stage 6 (2026-12-10): angle bounds for one step of a front (Lean: `Obukhov/Exposure.lean`)

**Outcome.** The one-step flip lemma of §9.3 is proved in **amplitude form**, with an explicit constant that is optimal, up to one correction term (the older wake).
The tail-energy form "D ≥ 1 − μ + δ" is not proved. The general question is still open.
After this stage: 11 Lean files, `lake --wfail build` 2548 jobs, audit 319 theorem declarations (57 required),
log `verification/2026-12-10-cloud-container-exposure.log`.

### 10.1 Setting

- **Tip phase.** A time interval [a, b] on which the wake Z_k is ≥ 0 and the tip Z_{k+1} is < 0 (on [a, b); b may be the flip time of the tip).
- **Exposure.** The site ahead (the ignition site) obeys −Z_{k+2}(b) ≤ −Z_{k+2}(a) · exp ∫_a^b |Z_{k+1}| dt (`ahead_le`, no sign assumption).
  So one step of the front is controlled by the exposure ∫ |Z_{k+1}| dt.

### 10.2 Results (all in Lean)

- **`tip_exposure`.** Over a tip phase,
  **√μ ∫_a^b |Z_{k+1}| dt ≤ π/2 + ½ ∫_a^b (Z_{k−1})⁺ dt.**
  The bound does not depend on the size of the tip.
  - Proof (`tip_angle`). The angle θ = arctan(Z_k / (√μ |Z_{k+1}|)) lies in [0, π/2).
  - Along the flow θ' = √μ|Z_{k+1}| − √μ|Z_{k+1}| Z_{k−1} Z_k / (μ Z_{k+1}² + Z_k²) + (a nonnegative term).
  - By AM–GM the middle term is at most ½ (Z_{k−1})⁺. Integrate and use θ < π/2.
- **`tip_exposure_zero`, `tip_exposure_sharp`.** With no older wake (the first site), √μ ∫ |Z_1| ≤ π/2.
  The constant is optimal. Z_0 = √μ tanh(√μ t), Z_1 = −sech(√μ t), Z_j = 0 (j ≥ 2) is an exact solution, and √μ ∫_0^T |Z_1| = arctan(sinh(√μ T)) → π/2.
- **`ignition_growth` (one-step amplitude bound).** Over a tip phase, if Z_{k+2}(a) ≤ 0,
  **|Z_{k+2}(b)| ≤ |Z_{k+2}(a)| · exp((π/2 + ½ ∫ (Z_{k−1})⁺) / √μ).**
  - For μ = 1/4 the pure factor is e^π ≈ 23.1.
  - So a front whose amplitude exceeds this factor times its pre-ignited neighbour collapses within one step, however large it is.
  - This is the one-step flip lemma in amplitude form. It holds up to the older-wake integral, which is not bounded a priori.
- **`pair_exposure`.** If also Z_{k+2} < 0 on [a, b], then √μ ∫ |Z_{k+2}| ≤ π/2 + (μ/2) ∫ Z_{k+3}² / |Z_{k+2}| (`pair_angle`, with the angle arctan(√μ |Z_{k+2}| / |Z_{k+1}|)).
- **`front_growth` (two steps).** Follow Z_{k+3} while first Z_{k+1} (on [a, b]) and then Z_{k+2} (on [b, c]) is the tip. Then
  **|Z_{k+3}(c)| ≤ |Z_{k+3}(a)| · exp(π/√μ + (√μ/2) ∫_a^b Z_{k+3}²/|Z_{k+2}| + (1/(2√μ)) ∫_b^c Z_k⁺).**
  - This is the "front ≤ κ × fuel" mechanism of §8, with κ = e^{π/√μ} (≈ 535 at μ = 1/4) times two correction factors.
  - The fuel here is the value of the site two steps ahead at the time the front was two sites behind.
- **`pair_energy`.** While Z_k ≥ 0 and Z_{k+2} ≤ 0, the quantity Z_{k+1}² + μ Z_{k+2}² is nonincreasing.
  At the flip of the tip this gives μ Z_{k+2}² ≤ (tip amplitude)² + μ (pre-ignited value)².
  So one step amplifies by at most 1/√μ beyond the pre-ignited value. This is the energy-efficient cascade, the other side of the dichotomy.

### 10.3 Numerical check (evidence only; `numerics/exposure.py`, `numerics/exposure2.py`)

μ = 1/4. Exposures and correction integrals are carried as extra ODE variables.

- **All tested phases satisfy the bounds.** 30 random signed data sets give 184 tip phases. The largest ratio of exposure to bound is 0.956 for `tip_exposure` and 0.970 for `pair_exposure` (49 applicable phases). So the bounds are nearly attained in some configurations.
- **Steady front** (fuel −k^{−0.6}, outputs `numerics/exposure2_steady.out`).
  - The ratios are 0.64 for `tip_exposure` and 0.78 for `pair_exposure`.
  - The two-step growth of the site two ahead is about 145 = e^{4.98}, against the proved bound e^{7.14} ≈ 1260.
  - The older-wake term adds 0.93 to the exponent and the leak term adds 0.001.
- **Big fronts** (A = 1 in uniform fuel f = 10^{−2}, 10^{−3}, 10^{−4}; `numerics/exposure.out`, `numerics/exposure2_big.out`).
  - The front collapses in its first step to 23–160 times the fuel ahead. The ratio then converges to about 142.
  - In the collapse phase the older-wake term is large (5.3 for f = 10^{−4}): the old wake behind a collapsed front blocks the new wake, so the tip lives longer.

### 10.4 What is still missing

1. **The older-wake integral** ∫ (Z_{k−1})⁺ over a tip phase has no a priori bound. It is large right after a collapse. Bounding it needs control of the positive wake behind the front.
2. **The forward-leak integral** ∫ Z_{k+3}²/|Z_{k+2}| is tiny in every test but is not bounded a priori.
3. **The fuel itself.** The bounds compare the front with a site ahead of it. Inside long runs that site still grows by the Riccati mechanism. This is the original Kiselev–Zlatoš difficulty, and these bounds do not address it.
4. **Tail-energy form.** D ≥ 1 − μ + δ would also need the energy of every site beyond the ignition site, which these bounds do not control.

### 10.5 Literature note

Two web searches on 2026-12-10 (dyadic-model fronts, angle estimates, the tanh/sech two-mode solution) found no source for the exposure bound. One unrelated hit was checked (arXiv:2603.11892, a shell-model paper).
The tanh/sech solution is the standard exact solution of a two-mode truncation and is surely known. The arctan phase-plane angle is a standard device for 2×2 quadratic systems.
The sources of §9.4 were not re-read for this stage, so this note does not establish novelty.

## 11. Stage 7 (2026-12-10): the older-wake factor has no a priori bound (Lean: `Obukhov/Blocking.lean`)

**Outcome.** Item 1 of §10.4 asked for an a priori bound on the older-wake integral ∫ (Z_{k−1})⁺ of a tip phase. **No such bound exists.**
- **Proved (Lean).** A tip phase can have arbitrarily large exposure √μ ∫ |tip| (`exposure_unbounded`), because an older wake that cannot decay keeps the wake small and the tip alive (`blocked_tip`).
- **Seen numerically.** A second mechanism works at interior sites: the tip *stalls* behind a slowly decaying chain of positive sites, and its exposure grows like the logarithm of time.
- **What survives (Lean).** The energy cap, now from any intermediate time (`step_cap`). A blocked step leaves a small wake (`wake_le`). The older wake itself drains backward like a front (`older_exposure`); its two correction terms are exactly the two mechanisms.
- **Seen numerically.** Blocked steps never come in pairs, and the logarithm of front/fuel contracts toward a fixed level. This suggests a two-step form of the missing lemma (§11.3, conjecture).
- **Not addressed.** The Riccati growth of the fuel (§10.4 item 3). The general question is still open.

After this stage: 12 Lean files, `lake --wfail build` 2549 jobs, audit 348 theorem declarations (64 required),
log `verification/2026-12-10-cloud-container-blocking.log`.

### 11.1 Results (all in Lean)

Notation as in §10: during a tip phase of site k+1 on [a, b] the wake Z_k is ≥ 0 and the tip Z_{k+1} is < 0; Z_{k−1} is the older wake and Z_{k+2} the ignition site.

- **`tail_zero`.** If the datum vanishes from a site j ≥ 1 on, so does every solution on [0, T] (μ > 0).
  - Proof: the tail energy T_j = Σ_{i≥j} μ^{i−j} Z_i² has T_j' = −2 Z_{j−1} Z_j² ≤ 2M T_j (Stage 5 flux identity) and T_j(0) = 0.
- **`blocked_tip`.** Take the datum D e₀ − v₀ e₂ (older wake D > 0 at site 0, empty wake, tip −v₀ < 0). Every solution on [0, T] keeps Z₁ ≥ 0 > Z₂, so the whole of [0, T] is a tip phase, and
  **√μ ∫_0^T |Z₂| dt ≥ D/(√μ v₀) · (1 − exp(−μ v₀² T / D)).**
  - Mechanism: site 0 has no left neighbour, so Z₀' = μ Z₁² ≥ 0 and the older wake never decays (Z₀ ≥ D).
  - It keeps the wake below μ v₀²/D, so the tip decays at most like exp(−μ v₀² t / D).
  - Sites ≥ 3 stay zero (`tail_zero`), so nothing ahead pushes the tip.
- **`exposure_unbounded`.** For 0 < μ ≤ 1 and every M there are an ℓ² solution (from `global_existence`, Stage 1) and a T such that on [0, T] the wake Z₁ is ≥ 0, the tip Z₂ is < 0, and √μ ∫_0^T |Z₂| ≥ M.
  - So the older-wake term in `tip_exposure` cannot be dropped.
  - The example has no fuel. With fuel, the ignition factor itself is unbounded too, but that is shown only numerically (§11.2). `ahead_le` is an identity when the site beyond the ignition site vanishes.
  - `tip_exposure_sharp` (Stage 6) showed that π/2 is optimal without an older wake. This result shows that the older-wake term is necessary.
- **`step_cap`.** During a tip phase with Z_{k+2} ≤ 0 on [a, b], for every t ∈ [a, b]:
  **μ Z_{k+2}(b)² ≤ Z_{k+1}(t)² + μ (Z_{k+2}(a) · exp ∫_a^t |Z_{k+1}|)².**
  - The new tip is bounded by what is left of the old tip at time t plus what the ignition site has gained by then.
  - t = a gives the energy cap (`pair_energy`), and t = b the ignition bound.
  - This is the bound that covers both mechanisms. A blocked tip keeps its energy but can only pass it on (cap 1/√μ). A stalled tip loses its energy while the ignition site grows.
- **`wake_le`.** While the site behind Z_m is ≥ q > 0, Z_m ≥ 0 and Z_{m+1}² ≤ V²:
  **Z_m(t) ≤ Z_m(a) e^{−q(t−a)} + μ V²/q.**
  - In a blocked phase (m the wake, q a lower bound on the older wake, V a bound on the tip), the wake handed to the next step is at most about μV²/q. So the next step has a small older wake.
- **`older_exposure`** (with `older_angle`). While Z_k ≥ 0 and Z_{k+1} > 0,
  **√μ ∫ Z_{k+1} ≤ π/2 + ½ ∫ (Z_{k−1})⁺ + (μ/2) ∫ Z_{k+2}² / Z_{k+1}.**
  - Proof: the angle ψ = arctan(Z_k / (√μ Z_{k+1})) lies in [0, π/2) and ψ' ≥ √μ Z_{k+1} − ½ (Z_{k−1})⁺ − μ Z_{k+2}²/(2 Z_{k+1}). No flip is needed. This is the mirror image of `pair_exposure`.
  - Read with Z_{k+1} as the older wake of a tip at k+3. The older-wake integral is then at most π/(2√μ) plus two corrections:
    - a large site two behind the older wake, which *shields* it from draining;
    - *refilling* from the wake ahead of it.
  - The bound needs a site behind the older wake, and the boundary site 0 has none. That is why `blocked_tip` lives there.

### 11.2 Numerics (evidence only; `numerics/blocking.py`, outputs `numerics/blocking_*.out`)

Setup:
- μ = 1/4. The plain lattice ODE is solved with dense output (LSODA, rtol 10⁻¹⁰, atol 10⁻¹³).
- Per-phase integrals use 8-point Gauss–Legendre on each solver step.
- Carrying the integrals as ODE variables, as in Stage 6, made LSODA fail here. The exact loss integrand jumps where both neighbours vanish.
- Columns: exposure √μX; the Stage 6 bound π/2 − θ₀ + W/2; the exact loss term L, with √μX ≤ π/2 − θ₀ + L; ignition factor; new tip / energy cap √(v₀²/μ + u₀²); D₀/R₀ = older wake over the wake–tip radius √(P² + μv²) at phase start.

**Blocked-tip examples** (`blocking_block.out`). Datum Z_s = D, Z_{s+1} = 0, Z_{s+2} = −1, fuel −f on the next 8 sites. Only the first tip phase is analysed.
- **Boundary, s = 0.** For D ≥ 3 the step is energy-efficient.
  - New tip / cap is 0.48–0.99.
  - The ignition factor is close to 2/f: 1.3·10³–2.0·10³ for f = 10⁻³ and 0.95·10⁶–2.0·10⁶ for f = 10⁻⁶.
  - √μX ≈ ½ ln(2/f) (3.80 and 7.25 at D = 300). This is exactly the exposure the ignition site needs to reach the cap.
  - The Stage 6 bound is very loose here (up to 2294); the actual loss term is at most 7.25.
- **Interior, s = 4** (sites 0–3 zero). The older wake drains into site 3, but the exposure still grows as f → 0.
  - √μX = 2.5–3.2 for f = 10⁻³ and 4.0–6.2 for f = 10⁻⁶. Ignition factors are 147–635 and 3.1·10³–2.5·10⁵.
  - The step is not energy-efficient (new tip / cap 0.002–0.32), and the phase lasts up to t ≈ 944.
  - This is the **stall**. The tip, the wake and the older wake decay together, roughly like 1/t, while the energy drains backward to site 0. So the exposure grows like log t until the ignition site catches up with the decayed tip.
- **Shielded interior, "comb", s = 6.** Z₄, Z₂, Z₀ = DG, DG², DG³ with G = 4D/μ + 10. It behaves like the boundary case: new tip / cap is 0.88–0.96 for D = 30 and 300 with f = 10⁻³.
- **No fuel, boundary** (`blocking_lower.out`). √μ ∫_0^T |Z₂| grows without bound.
  - For D = v₀ = 1 it is 3.0, 12.3 and 43.0 at T = 10, 100 and 1000.
  - For large T this approaches √(2DT) (44.7 at T = 1000). That value is a heuristic: with a quasi-steady wake P ≈ μv²/D the tip obeys v' ≈ −μv³/D.
  - The Lean lower bound of `blocked_tip` is below the computed value in every case. It saturates at D/(√μ v₀) because it only uses Z₁ ≤ μv₀²/D.

**Multi-step** (`blocking_multi.out`). A front of amplitude 1 enters constant fuel −f (f = 10⁻⁴ and 10⁻⁶; horizon 0.06/f, about 4–6 tip phases) behind four configurations:
- A: boundary older wake Z₀ = 30;
- B: interior older wake Z₄ = 0.3;
- C: comb behind Z₆ = 30;
- D: no wake.

Findings:
- **First step from the huge ratio r = v₀/f.** Blocked steps (A, C) raise r by up to 1/√μ: 10⁶ → 1.8·10⁶. Stalled steps (B, D) give r → r^{0.58–0.62} for f = 10⁻⁶ (10⁶ → 3.1·10³ and 5.0·10³) and r^{0.55–0.68} for f = 10⁻⁴.
- **Alternation.** Afterwards, in A, C, D and in B for f = 10⁻⁶, phases with D₀/R₀ between 1.4 and 3000 (blocked) alternate with phases with D₀/R₀ < 0.09. B for f = 10⁻⁴ stays at 0.6–0.92. No two consecutive phases have D₀/R₀ > 1.
  - The step after a blocked one has exposure √μX = 1.29–1.61, about π/2, and collapses the front.
- **Stage 6 constant attained.** Two steps after the initial blocked step of A and C, the ratio is 532–537. Stage 6's two-step constant is e^{π/√μ} = e^{2π} ≈ 535.5.
  - The site two ahead grows by about e^π = 23.1 in the blocked step (`pair_exposure` nearly saturated) and by about e^π in the following collapse (`tip_exposure` nearly saturated, with an older wake of almost zero).
  - So the constant of `front_growth` is attained to within 1% there.
- **Log contraction.** ln(v₀/f) settles in 5.1–7.0 (ratio 160–1060) for both values of f.
  - In every run it decreased over every two consecutive steps.
  - Example A, f = 10⁻⁶: 13.8, 14.4, 6.28, 6.97, 6.03, 6.15.
  - Example D, f = 10⁻⁶: 13.8, 8.52, 6.17, 6.39, 5.78.
- **Preheating.** The ignition site enters each phase already preheated by the previous phase. The factor u₀/f is 16–23 after a blocked step, 1.0–8.3 after a collapse, and 6.7–19.5 after the initial stall.
- **Scope.** f·T ≤ 0.06 in these runs, so the fuel's own Riccati growth plays no role. They test only the front-versus-fuel part.

**Statistics** (`blocking_fronts.out`, `blocking_random.out`):
- Data sets:
  - steady front (fuel −k^{−0.6}) plus big fronts in uniform fuel: 121 phases, 117 consecutive pairs;
  - random signed data, 20 of the 40 trials with large positive spikes: 286 phases, 45 consecutive pairs.
- No consecutive pair of phases has D₀/R₀ > 1 in either set.
- The largest older-wake integral W is 5.28 and 8.75. The largest min(W_n, W_{n+1}) over consecutive pairs is 1.05 and 2.16.
- Every phase satisfies the Stage 6 bound (largest ratio 0.756 and 0.709). The backward-front bound of `older_exposure` also holds (steady front: left side 0.46, right side 1.09).
- An analytic variant charges only the excess of the older wake over ε times the wake–tip radius: (1 − ε)√μX ≤ π/2 − θ₀ + ½ ∫ (D − εR)⁺. It follows from D sinθ cosθ ≤ ε√μv + ½(D − εR)⁺. It does not improve the numbers (columns "eps"), and it is not formalized.

### 11.3 Reformulated missing lemma (conjecture, not proved)

Since the older-wake factor is unbounded, the "front ≤ κ × fuel" lemma of §8 cannot come from a one-step bound. The numerics support a two-step statement instead.

- **Two-step contraction (conjecture).** For slowly varying fuel there are γ < 1 and C, depending on μ, such that
  ln(v_{n+2}/f_{n+2}) ≤ max(γ ln(v_n/f_n), C).
  Here v_n is the tip at the start of phase n and f_n the fuel ahead of it.
- **Ingredients and their status:**
  - (a) A blocked step leaves a small wake (`wake_le`, proved). No two consecutive blocked phases were observed.
  - (b) A blocked step amplifies by at most 1/√μ (`pair_energy`, `step_cap`, proved).
  - (c) An unblocked step collapses the front (`ignition_growth` with a small older wake, proved). Observed: √μX ≈ π/2.
  - (d) A stalled step contracts ln r by about 0.6 (numerics only).
- **Use.** Together with control of the fuel's own Riccati growth, this would give the crossing-time argument of §6.3.

What remains unproved:
1. **The two-step contraction itself.** The obstacle: the duration of the step after a blocked one is not bounded a priori. So `wake_le` does not by itself bound that step's older-wake integral (the wake can refill).
2. **The stall at interior sites** is only numerical. No Lean statement covers it.
3. **The Riccati growth of the fuel** inside long runs (§10.4 item 3) is untouched.
4. **The forward-leak integral and the tail-energy form** (§10.4 items 2 and 4) are untouched.

### 11.4 Literature note

Two web searches on 2026-12-10 covered the inviscid Obukhov model in the critical space, fronts and blow-up, and positive modes blocking a cascade in dyadic models.
- Checked: arXiv:2605.13827 (S. Palasek, "Finite-Time Blow-Up in an Elementary Model of the 3D Navier–Stokes Equations", read via a stored copy). It proves blow-up for an Obukhov variant with superexponential scales N_k = N₀^{b^k}. It treats the high-high-low term as negligible.
- It does not treat H^α for the geometric-scale model, fronts, wakes or exposure estimates.
- Nothing on blocking by positive modes or on the exposure bounds was found.
- The arctan angle is the same standard device as in §10.5.
- This note does not establish novelty.

## 12. Stage 8 (2026-12-10): the step after a blocked one contracts the front (Lean: `Obukhov/Collapse.lean`)

**Outcome.** §11.3 left one obstacle for the two-step contraction: the step after a blocked one has no a priori duration, so its older wake can refill. Stage 8 does without durations. It measures the refill by how far the tip has decayed, not by time, and it stops the step once the tip has decayed by a fixed factor κ.
- **Proved (Lean).** A *clean* step, one whose older wake starts below ρ_c √μ V (V the tip at the start), ends with a new tip at most κV/√μ + C w₀, where κ ≥ e^{−L} and w₀ is the fuel ahead (`clean_step_bound`). Combined with the energy cap of the step before, two steps contract the front by the factor κ/μ, up to fuel terms (`two_step`). For every μ ∈ (0, 1] the parameters can be chosen with κ/μ < 1 (pen-and-paper argument, §12.3).
- **Proved (Lean).** After a strongly blocked step (older wake ≥ q throughout), the next step is either clean or starts with a tip below √μ v₁²/(q ρ_c) (`blocked_then_clean`). So a strongly blocked step followed by any step also contracts.
- **Explicit instance μ = 1/4 (Lean).** −Z_{m+4}(c) ≤ (4/5) v₁ + (2/5) u₁ + 201 e^{20} w₀ (`two_step_quarter`, `blocked_then_clean_quarter`).
- **Not proved.** The Lean ranges do not cover the pairs seen in the numerics (§12.5). At μ = 1/4 the second step must start with D₀/R₀ ≤ 0.01 (observed clean steps: up to 0.09), or the first step must be blocked by q ≥ 125 v₁ (observed blocked steps start with D₀/R₀ between 1.4 and 3000). The fuel constant 201 e^{20} ≈ 9.7·10¹⁰ is far from sharp. Chains of steps with preheated fuel, the interior stall, the Riccati growth of the fuel and the forward leak are not addressed. The general question is still open.

After this stage: 13 Lean files, `lake --wfail build` 2550 jobs, audit 390 theorem declarations (78 required),
log `verification/2026-12-10-cloud-container-collapse.log`.

### 12.1 Setting

A tip phase on [b, c], numbered from the older wake Z_m:
- E = Z_{m−1}, the site behind the older wake (zero at the boundary; `prev` in Lean);
- D = Z_m, the older wake;
- P = Z_{m+1}, the wake;
- v = −Z_{m+2}, the tip;
- w = −Z_{m+3}, the ignition site.

The equations read D' = μP² − ED, P' = μv² − DP, v' = −μw² − Pv and w' = vw − μZ_{m+4}².

A *clean step* has E, D, P ≥ 0 and w ≥ 0 on [b, c], v > 0 on [b, c) and v(c) ≥ 0. It starts at the flip of the previous tip: P(b) = 0, v(b) = V > 0, D(b) = D₀, w(b) = w₀. Write R² = P² + μv², so that R(b) = R₀ = √μ V, and X(t) = ∫_b^t v; the exposure of §10 is √μ X.

### 12.2 Results (all in Lean)

**Refill measured by the decay of the tip.**
- `tip_antitone`: the tip v is nonincreasing during a tip phase. The same comparison (`ahead_le`) gives v(t) ≤ V exp(−∫_b^t P), that is, **∫_b^t P ≤ ln(V/v(t))**, however long the phase lasts.
- `refill_le`: if E, D ≥ 0 and 0 ≤ P ≤ B on [b, t], then **D(t) ≤ D₀ + μB ∫_b^t P.**
  - With B = R₀ (allowed by `pair_energy`) the older wake grows by at most μ√μ V ln(V/v) while the tip decays from V to v.
- `pair_energy_lower`: under the same hypotheses, with I = ∫_b^t P,
  **R(t)² ≥ R₀² − B (2D₀ I + μB I²) − 2μ² ∫_b^t v w².**
  - Proof: (R²)' = −2DP² − 2μ²vw², and ∫ DP² ≤ B ∫ (D₀ + μB I) P.
  - The last term is the energy handed to the ignition site. Adding μ²w² to R² would replace it by the forward leak 2μ³ ∫ w Z_{m+4}², which is not controlled; a first numerical check of that version failed.

**Angle.**
- `clean_angle_closed`: θ = arctan(P/(√μ v)) satisfies θ' = √μ v (1 − DP/R²) + μ^{3/2} P w²/R². So if DP ≤ ρR² on [a, b], then
  **(1 − ρ) √μ (X(b) − X(a)) < π/2 − θ(a).**
  It is stated for scalar functions with one-sided derivatives.

**The clean step.**
- `clean_pointwise`, `clean_region_DP`: suppose that on [b, t′] the tip stays ≥ κV with κ ≥ e^{−L}, the ignition site stays ≤ ηV, and √μ X ≤ Ξ. If D₀ ≤ ρ_c √μ V and
  **(ρ_c + μL)² ≤ ρ² (1 − 2ρ_c L − μL² − 2√μ η² Ξ),**
  then DP ≤ ρR² on [b, t′].
  - Proof: I ≤ ln(V/v) ≤ L, so D ≤ (ρ_c + μL) R₀ by the refill bound, and R² ≥ (1 − 2ρ_c L − μL² − 2√μ η² Ξ) R₀² by the energy bound. Hence D ≤ ρR, and P ≤ R gives DP ≤ ρR².
- `clean_exposure`: under the same hypotheses, (1 − ρ) √μ X(t′) < π/2.
- `clean_step`: if moreover κ ≤ 1, π/2 ≤ (1 − ρ) Ξ and w₀ e^{Ξ/√μ} ≤ ηV, then
  **μ w(c)² ≤ κ² V² + μ (w₀ e^{Ξ/√μ})².**
  - Proof, a bootstrap: while √μ X ≤ Ξ the ignition site obeys w ≤ w₀ e^X ≤ ηV (`ahead_le`), so `clean_exposure` applies and gives √μ X < Ξ strictly. By continuity this persists until the time T where v = κV, or up to c if the tip stays above κV.
  - At T, `step_cap` gives μ w(c)² ≤ v(T)² + μ (w₀ e^{X(T)})². If the tip stays above κV, `ahead_le` bounds w(c) directly.
- `clean_step_bound`: for η > 0 and without the size condition on w₀,
  **w(c) ≤ κV/√μ + (1 + 1/(η√μ)) e^{Ξ/√μ} w₀.**
  If w₀ e^{Ξ/√μ} > ηV, the energy cap of `pair_energy` alone gives w(c) ≤ V/√μ + w₀, which is smaller than the right side.

**Two steps.**
- `two_step`: let [a, b] be a phase with wake Z_{m+1} ≥ 0 and Z_{m+3} ≤ 0, with Z_{m+2}(a) ≤ 0, ending at the flip Z_{m+2}(b) = 0. Let [b, c] be a clean step for the tip Z_{m+3}, with older wake Z_{m+1}(b) ≤ ρ_c √μ V. Then
  **−Z_{m+4}(c) ≤ (κ/μ) v₁ + (κ/√μ) u₁ + C w₀,   C = (1 + 1/(η√μ)) e^{Ξ/√μ},**
  where v₁ = −Z_{m+2}(a), u₁ = −Z_{m+3}(a) and w₀ = −Z_{m+4}(b).
  - The first phase enters only through the energy cap V ≤ v₁/√μ + u₁ (`pair_energy`).
- `blocked_then_clean`: as `two_step`, but instead of a clean second step assume that the first phase starts at a flip (Z_{m+1}(a) = 0), that its tip Z_{m+2} stays ≤ 0, and that its older wake Z_m stays ≥ q > 0. Then
  **−Z_{m+4}(c) ≤ max((κ/μ) v₁ + (κ/√μ) u₁, v₁²/(q ρ_c)) + C w₀.**
  - Proof: `wake_le` with `tip_antitone` gives Z_{m+1}(b) ≤ μ v₁²/q. If this is ≤ ρ_c √μ V, `two_step` applies. Otherwise V < √μ v₁²/(q ρ_c), and the energy cap of the second step suffices.

### 12.3 Parameters and the instance μ = 1/4

- **Window.** Contraction needs κ/μ < 1, so L > ln(1/μ). As ρ_c, η → 0 and ρ → 1 the parameter inequality becomes L < L_max = 1/√(μ(1 + μ)).
  - The window ln(1/μ) < L < L_max is nonempty for every μ ∈ (0, 1]. With x = 1/μ ≥ 1: ln x ≤ (x − 1)/√x < x/√(x + 1) = L_max.
  - Small ρ_c, η > 0 and some ρ < 1 then work, because the inequality is strict.
  - This argument is pen-and-paper. Only the instance below is in Lean.
- **Instance μ = 1/4** (`two_step_quarter`, `blocked_then_clean_quarter`): κ = 1/5, L = 33/20, ρ_c = η = 1/100, ρ = 4/5, Ξ = 10.
  - Checks in Lean: e^{−33/20} ≤ 1/5 (`exp_neg_33_20_le`, from e^{x} ≥ 1 + x + x²/2 at x = 33/80); π/2 ≤ (1/5)·10 = 2; (ρ_c + μL)² = 0.17851 ≤ 0.64 × 0.28538 = 0.18264.
  - Constants: κ/μ = 4/5, κ/√μ = 2/5, C = 201 e^{20}.
  - `two_step_quarter`: if Z_{m+1}(b) ≤ V/200 at the start of the second step, then **−Z_{m+4}(c) ≤ (4/5) v₁ + (2/5) u₁ + 201 e^{20} w₀.**
  - `blocked_then_clean_quarter`: if the first phase starts at a flip and its older wake stays ≥ q ≥ 125 v₁ (q > 0), the same bound holds with no condition on the second step, because then v₁²/(q ρ_c) ≤ (4/5) v₁.

### 12.4 Numerics (evidence only; `numerics/collapse.py`, outputs `numerics/collapse_check.out`, `numerics/collapse_window.out`)

**`check`.** The tip phases of the Stage 7 multi-step runs (configurations A–D, f = 10⁻⁴ and 10⁻⁶) and of 12 random runs.
- There are 155 phases; 38 of them satisfy E, D, P, w ≥ 0 (the hypotheses of the refill and energy bounds).
- The inequalities are evaluated at the solver's step points, where the per-step Gauss–Legendre sums give the integrals.
- Refill: the largest (D − D₀ − μR₀ I)/R₀ is 0 (≤ 0 expected).
- Decay: the largest I − ln(V/v) is 1.2·10⁻¹⁰ (≤ 0 expected; quadrature level).
- Energy: the smallest margin divided by R₀² is −1.4·10⁻¹⁵ (≥ 0 expected; round-off level).
- Clean phases (D₀/R₀ ≤ 0.04, starting at a flip): 10.
  - The largest √μ X until v = V/5 is 1.411, below π/2 as the angle bound predicts for small ρ.
  - The largest new tip / V is 0.617. Among the 3 phases with w₀/V < 10⁻³ it is 0.016. The Lean bound is κ/√μ = 0.4 plus C w₀/V.
- The two-step bound itself is not tested. In the tabulated phases w₀/V ≥ 10⁻⁶, so its fuel term 201 e^{20} w₀ exceeds V and the bound holds trivially there.

**`window`** (η → 0, ρ → 1):

| μ | ln(1/μ) | L_max | largest ρ_c with L = ln(1/μ) + 0.05 | κ/μ at ρ_c = 0, L = 0.9 L_max |
| --- | --- | --- | --- | --- |
| 0.02 | 3.912 | 7.001 | 0.083 | 0.092 |
| 0.05 | 2.996 | 4.364 | 0.079 | 0.394 |
| 0.10 | 2.303 | 3.015 | 0.075 | 0.663 |
| 0.20 | 1.609 | 2.041 | 0.083 | 0.796 |
| 0.25 | 1.386 | 1.789 | 0.096 | 0.800 |
| 0.40 | 0.916 | 1.336 | 0.166 | 0.751 |
| 0.50 | 0.693 | 1.155 | 0.238 | 0.707 |
| 0.75 | 0.288 | 0.873 | 0.504 | 0.608 |
| 0.90 | 0.105 | 0.765 | 0.728 | 0.558 |
| 1.00 | 0.000 | 0.707 | 0.903 | 0.529 |

### 12.5 What is still missing

1. **Moderately blocked pairs.** At μ = 1/4 the Lean instance needs D₀/R₀ ≤ 0.01 at the start of the second step, or an older wake ≥ 125 v₁ (D/R₀ ≥ 250) throughout the first step.
   - The pairs observed in Stage 7 are blocked phases starting with D₀/R₀ between 1.4 and 3000, followed by clean phases with D₀/R₀ < 0.09.
   - Wider parameters exist: at μ = 1/4 the window allows ρ_c up to 0.096 with contraction factor about 0.95. They are not formalized, need ρ close to 1 (so Ξ and C grow), and still leave blocked phases with D/R₀ below about 20 uncovered.
   - A third case, or a sharper refill bound, is needed.
2. **The fuel constant.** C = (1 + 1/(η√μ)) e^{Ξ/√μ} (201 e^{20} at μ = 1/4) comes from the crude bound w ≤ w₀ e^X with √μ X ≤ Ξ. At μ = 1/4 the bound is informative only when the fuel ahead is below about 10⁻¹¹ of the front. The observed ignition factor of a collapse step is about e^π ≈ 23 (Stage 7). Getting closer needs the sharp exposure π/2 instead of Ξ ≥ π/(2(1 − ρ)).
3. **Chains and preheating.** The theorems cover one pair of steps. The fuel terms u₁ and w₀ are themselves preheated by earlier phases (Stage 7 numerics: factors 1–23), and bounding that needs the exposure of the preceding phases, which is unbounded for blocked phases (§11). Iterating the bound into ln(v_{n+2}/f_{n+2}) ≤ max(γ ln(v_n/f_n), C) is not done.
4. **Untouched:** the interior stall (§11.3 item 2), the Riccati growth of the fuel in long runs, the forward-leak integral and the tail-energy form. The Kiselev–Zlatoš question is still open.

### 12.6 Literature note

Two web searches on 2026-12-10 covered the inviscid Obukhov model in the critical space, and fronts in dyadic or shell models that are blocked by positive modes or treated by angle estimates.
- The S. Looi seminar page (Princeton, 2 April 2026) was checked again; see §1. It concerns the viscous model. Its abstract mentions the global regularity of the inviscid model, whose proof uses exact energy conservation, only as a contrast, and states no result on inviscid critical data.
- Tuteri, Chibbaro and Alexakis, arXiv:2603.11892 and arXiv:2601.04788 (multi-branch shell models on trees): stationary cascades and their statistics. They do not treat fronts or critical-space regularity.
- Nothing was found on bounding the refill of a wake by the decay of the tip, or on a two-step contraction of fronts. The tools (comparison, the arctan angle, a continuity bootstrap) are standard.
- This note does not establish novelty.

## 13. Stage 9 (2026-12-10): shielding and capped older wakes (Lean: `Obukhov/Shield.lean`)

**Outcome.** Stage 8 bounded the refill of the older wake by μR₀ ln(V/v). That is close to what an older wake receives when nothing drains it (§13.1). So it allows only tiny older wakes (D₀ ≤ 0.01 R₀ at μ = 1/4), and through the parameter condition it leads to the fuel constant 201 e^{20}. In the numerics the older wake of a clean step stays smaller: at most 0.134 R₀ in the covered phases, against about 0.33 R₀ in an idealised step without a drain. The site behind it drains it, and that site is the large older wake of the preceding blocked step (*shielding*).
- **Proved (Lean).** A *capped* step, whose older wake stays ≤ δR₀ while its tip decays to κV, ends with a new tip ≤ κV/√μ + C w₀ (`capped_step_bound`). The parameter condition δ² ≤ ρ²(1 − 2δL − 2√μη²Ξ) has no refill term.
- **Proved (Lean).** Two steps contract by κ/μ, up to fuel terms, when *either* of them is capped (`capped_two_step`, `capped_then_any`).
- **Proved (Lean).** Shielding turns the cap into a lower bound on the site behind: if that site stays ≥ q, the older wake stays ≤ D(b) + μ²V²/q (`shield_cap`, `shielded_two_step`).
- **Instance μ = 1/4 (Lean).** Cap 0.15 R₀, contraction factor 4/5, fuel constant 11 e^{16/3} ≈ 2.3·10³, against 201 e^{20} ≈ 9.8·10¹⁰ in Stage 8 (`capped_two_step_quarter`, `capped_then_any_quarter`).
- **Seen numerically.** In the four multi-step runs, 24 of the 29 consecutive pairs of steps satisfy the hypotheses of one of the two μ = 1/4 instances; their capped phases have caps 0.0022–0.134. The other 5 pairs belong to the initial transient of runs B and D. With the observed lower bound for the site behind, `shielded_two_step` supplies the cap in 9 pairs. No Lean bound is violated.
- **Not proved.** The cap is checked a posteriori. In Lean it follows only from shielding, which needs a lower bound for the site behind over the whole step, or from Stage 8's refill bound. The bounds show contraction only when the fuel is below about 10⁻⁴ of the front, while settled fronts in the runs are only 15–26 times the fuel. The initial transient, chains with preheated fuel and the Riccati growth of the fuel are not addressed. The general question is still open.

After this stage: 14 Lean files, `lake --wfail build` 2551 jobs, audit 418 theorem declarations (90 required),
log `verification/2026-12-10-cloud-container-shield.log`.

### 13.1 The cap, and why the Stage 8 refill bound is weak

Notation of §12.1: older wake D = Z_m, wake P = Z_{m+1}, tip v = −Z_{m+2}, ignition site w = −Z_{m+3}, and E = Z_{m−1} behind the older wake. The step starts at a flip: P(b) = 0, v(b) = V, w(b) = w₀, R₀ = √μ V.
- **Cap δ.** D(t) ≤ δ R₀ at every t with v(t) ≥ κV. Since the tip is nonincreasing (`tip_antitone`), these t form an initial interval of the step.
- **Heuristic, not proved.** Take the idealised clean dynamics: R constant, D ≪ R, θ' = √μ v, and no drain (E = 0). The older wake then receives μ∫P² = μR₀ (ln(sec θ + tan θ) − sin θ). That is about 0.33 R₀ when v = V/5 at μ = 1/4, against the Stage 8 bound μR₀ ln 5 ≈ 0.40 R₀. So the Stage 8 bound is nearly sharp for an undrained older wake. The observed caps (at most 0.134 in the covered phases) are smaller, which points to the drain by E (§13.3).

### 13.2 Results (all in Lean)

- **`pair_energy_capped`.** If 0 ≤ D ≤ D_m and 0 ≤ P ≤ B on [a, t], then **R(t)² ≥ R(a)² − 2 D_m B ∫P − 2μ² ∫ v w².** No condition on E is needed.
- **`capped_pointwise`, `capped_region_DP`.** Suppose that, while v ≥ κV (κ ≥ e^{−L}), w ≤ ηV, √μ X ≤ Ξ and D ≤ δR₀, the parameters satisfy **δ² ≤ ρ² (1 − 2δL − 2√μ η² Ξ).** Then DP ≤ ρR².
  - Proof: ∫P ≤ L, so R² ≥ (1 − 2δL − 2√μη²Ξ) R₀². Hence D ≤ ρR, and P ≤ R gives the claim.
- **`capped_exposure`.** Under the same hypotheses, (1 − ρ) √μ X < π/2.
- **`capped_step`, `capped_step_bound`.** The bootstrap of `clean_step`, with the cap in place of the refill bound. If w₀ e^{Ξ/√μ} ≤ ηV, then μ w(c)² ≤ κ²V² + μ (w₀ e^{Ξ/√μ})². In general,
  **w(c) ≤ κV/√μ + (1 + 1/(η√μ)) e^{Ξ/√μ} w₀.**
- **`capped_two_step`.** A phase ends at the flip of Z_{m+2}, with wake Z_{m+1} ≥ 0 and Z_{m+3} ≤ 0. A capped step for the tip Z_{m+3} follows. Then **−Z_{m+4}(c) ≤ (κ/μ) v₁ + (κ/√μ) u₁ + C w₀**, with v₁ = −Z_{m+2}(a), u₁ = −Z_{m+3}(a), w₀ = −Z_{m+4}(b) and C = (1 + 1/(η√μ)) e^{Ξ/√μ}, as in `two_step` (§12.2).
- **`capped_then_any`.** A capped step for the tip Z_{m+2} starts at a flip. It is followed by any interval on which the old tip Z_{m+2} is ≥ 0 and Z_{m+4} ≤ 0. Then
  **−Z_{m+4}(c) ≤ (κ/μ) v₁ + (C/√μ) u₁ + w₀′,** with w₀′ = −Z_{m+4}(b).
  - The second interval enters only through its energy cap.
  - So when every second step of a sequence is capped and the sign hypotheses hold, every pair of consecutive steps satisfies one of the two bounds.
- **`shield_cap`.** If E ≥ q > 0 on [b, c], with D ≥ 0, v ≥ 0 and P(b) = 0, then **D(t) ≤ D(b) + μ²V²/q** on [b, c], however long the step lasts.
  - Proof: `wake_le` one site further back, with P ≤ R₀ from `pair_energy`.
- **`shielded_two_step`.** This is `capped_two_step` with the cap supplied by `shield_cap`. It suffices that Z_m ≥ q on [b, c] and Z_{m+1}(b) + μ²V²/q ≤ δ√μ V, with V = −Z_{m+3}(b).
- **Instance μ = 1/4.** Parameters: δ = 3/20, κ = 1/5, L = 33/20, ρ = 1/4, Ξ = 8/3, η = 1/5.
  - Checks: δ² = 0.0225 ≤ ρ² (1 − 2δL − 2√μη²Ξ) = 239/9600 ≈ 0.0249. Also π/2 ≤ (3/4)(8/3) = 2 by π ≤ 4, and e^{−33/20} ≤ 1/5 (`exp_neg_33_20_le`).
  - `capped_two_step_quarter`: if Z_{m+1} ≤ (3/40) V while −Z_{m+3} ≥ V/5, then **−Z_{m+4}(c) ≤ (4/5) v₁ + (2/5) u₁ + 11 e^{16/3} w₀.**
  - `capped_then_any_quarter`: if Z_m ≤ (3/40) v₁ while −Z_{m+2} ≥ v₁/5, then **−Z_{m+4}(c) ≤ (4/5) v₁ + 22 e^{16/3} u₁ + w₀′.**
  - 11 e^{16/3} ≈ 2.3·10³. With π < 3.15 one could take Ξ = 2.1 and get 11 e^{4.2} ≈ 7.3·10² (pen and paper). It is not stated, because π < 3.15 (`Real.pi_lt_d2`) is in `Mathlib.Analysis.Real.Pi.Bounds`, which the project does not import.

### 13.3 Numerics (evidence only; `numerics/shield.py`, output `numerics/shield.out`)

Consecutive pairs of tip phases are taken from the Stage 7 multi-step runs (A–D, f = 10⁻⁴ and 10⁻⁶) and the 12 random runs of §12.4, with μ = 1/4. For each pair, cap1 and cap2 are the largest older wake divided by R₀ while the tip is ≥ 1/5 of its start, in the first and the second phase.
- **Coverage, multi-step runs.** There are 29 pairs, all with the sign hypotheses.
  - 24 are covered: 14 by `capped_two_step_quarter` and 10 by `capped_then_any_quarter`.
  - Every pair of runs A and C is covered, and every pair of run D at f = 10⁻⁶.
  - The 5 uncovered pairs belong to the initial transient of runs B (both f) and D (f = 10⁻⁴). In each of them both phases have cap ≥ 0.29.
  - The caps of the capped phases in the covered pairs range from 0.0022 to 0.134.
- **Random runs.** There are 26 pairs; 3 satisfy the sign hypotheses, and none is covered.
- **Shielding.** The condition of `shielded_two_step` (same constants, with q the observed minimum of the site behind over the second step) holds in 9 pairs. In the other 5 pairs covered by `capped_two_step_quarter`, the shielding bound is 0.158–0.375 R₀, above the cap 0.15 R₀, while the observed older wake stays at 0.091–0.134 R₀.
- **Comparison with Stage 8.** `two_step_quarter` (D₀ ≤ V/200) applies to 7 pairs.
- **Bounds.** No covered pair violates its Lean bound. The bound is below v₁ in only 5 of the 24 covered pairs.
  - Those 5 are the first two pairs of runs A and C and the first pair of run D, all at f = 10⁻⁶, with w₀/v₁ ≤ 2.3·10⁻⁵. There bound/v₁ is 0.84–0.87.
  - In the other 19, bound/v₁ is 5.8–150. In the 9 covered pairs where the front has settled (w₀/v₁ = 0.038–0.066, all covered by `capped_two_step_quarter`), bound/v₁ is 88–150, while the observed two-step ratio is 0.64–0.86.

### 13.4 What is still missing

1. **A priori caps.** The numerics check the cap a posteriori. In Lean it follows from shielding, which needs a lower bound for the site behind over the whole step (with the observed bound it holds in 9 pairs), or from Stage 8's refill bound (D₀ ≤ 0.01 R₀).
   - In the other 5 pairs covered by `capped_two_step_quarter`, the shielding bound exceeds the cap, yet the older wake stays below it. For the 10 pairs covered by `capped_then_any_quarter`, no shielded form is stated.
   - A sharper drain estimate is needed, for instance one that uses the decay of the tip (as in Stage 8) together with E. A lower bound for E itself needs control of the site behind E.
2. **The initial transient.** In the 5 uncovered pairs (runs B and D) both phases have caps ≥ 0.29, and the first phases are far from the block of 250 R₀ that `blocked_then_clean_quarter` (Stage 8) needs. These pairs contract strongly in the numerics (two-step ratios 0.0003–0.34), but no Lean statement covers them.
3. **Threshold.** At μ = 1/4, `capped_two_step_quarter` shows contraction only when w₀ < v₁/(5 · 11 e^{16/3}) ≈ 9·10⁻⁵ v₁, while settled fronts in the runs have w₀/v₁ = 0.038–0.066.
   - The loss comes from the factor 1 + 1/(η√μ) = 11 and from the exponent Ξ/√μ = 16/3 in place of π, the clean-step exposure bound of Stage 6 (√μX ≤ π/2 when the older wake vanishes).
4. **Chains, preheating, Riccati growth.** Unchanged from §12.5, items 3–4. The Kiselev–Zlatoš question is still open.

### 13.5 Literature note

One web search on 2026-12-10 (inviscid Obukhov model, critical H^α, Kiselev–Zlatoš question) returned the sources cited in §1 (Kiselev–Zlatoš, Cheskidov–Dai–Palasek, Palasek, the Looi seminar page) and older dyadic-model papers, among them Waleffe (arXiv:math/0410380) and Jeong–Li (arXiv:1406.2423). Nothing on shielding or capped older wakes was found. This note does not establish novelty.

## 14. Stage 10 (2026-12-10): shielded steps, where the older wake follows the wake (Lean: `Obukhov/Sharp.lean`)

**Outcome.** In Stage 9 the shield gave a constant bound for the older wake, D ≤ D(b) + μ²V²/q, which still had to be compared with a cap. In the numerics the older wake of a shielded step does more: it stays below a fixed fraction of the wake. Stage 10 proves this and puts it into the angle argument of Stage 6. The result is an exposure bound over the whole step, with no cap, no stopping time and no bootstrap. It bounds the new tip by a constant times the fuel, with no term in the old tip.
- **Proved (Lean).** If the site behind the older wake stays ≥ q and μB + rD_m ≤ rq, where B and D_m bound the wake and the older wake, then D(t) ≤ D(b)e^{−q(t−b)} + rP(t) (`shield_linear`).
- **Proved (Lean).** Take D_m = D(b) + μ²V²/q from Stage 9 and r = μ√μV/(q − D_m) or any larger r. Then (1 − r)√μ∫v ≤ π/2 + D(b)/(2q) over the whole step (`shielded_exposure`). The new tip is at most exp((π/2 + D(b)/(2q))/((1 − r)√μ)) times the fuel (`shielded_ignition`). After a shielded step, the tip two sites ahead is at most that factor divided by √μ, times the fuel of the first step, plus the fuel of the second (`shielded_then_any`).
- **Instance μ = 1/4 (Lean).** If the site behind stays ≥ 3V/4 and the older wake starts ≤ V/32, the factor is exp(5π/4 + 5/96) ≈ 53.5, and two steps give ≤ 2 exp(5π/4 + 5/96) u₁ + w₀′ ≈ 107 u₁ + w₀′ (`shielded_ignition_quarter`, `shielded_then_any_quarter`).
- **Seen numerically.** With the observed lower bound for the site behind, 15 of the 29 tip phases of the multi-step runs are shielded. In runs A, C and D shielded and unshielded phases alternate. The linear bound holds up to round-off. In the 12 shielded phases with r̄ ≤ 0.25 the bound e^{X̄} on the ignition factor is 1.01–3.22 times the observed e^X (X = ∫v, X̄ the bound of `shielded_exposure`). The μ = 1/4 instance applies to 11 phases (observed factor 15.1–24.8, bound 53.5). On the 9 pairs it covers, its bound is 2.3–6.6 times the observed new tip; the Stage 9 bounds on the same pairs are 125–1,450 times it.
- **Not proved.** The shield is still a hypothesis, checked a posteriori. Every pair covered here was already covered by a Stage 9 instance, so coverage stays at 24 of 29 pairs. The pair bound is below the old front v₁ only when u₁/v₁ is below about 0.009. In the 4 later pairs u₁/v₁ = 0.022–0.026 and the bound is 2.3–2.8 v₁, while the observed new tip is 0.42–0.45 v₁. Chains, the preheating and Riccati growth of the fuel, and the initial transient are not addressed. The general question is still open.

After this stage: 15 Lean files, `lake --wfail build` 2552 jobs, audit 436 theorem declarations (101 required),
log `verification/2026-12-10-cloud-container-sharp.log`.

### 14.1 Results (all in Lean)

Notation of §13.1: E = Z_{m−1}, older wake D = Z_m, wake P = Z_{m+1}, tip v = −Z_{m+2}, ignition site w = −Z_{m+3}, R² = P² + μv². The step runs on [b, c] from the flip of Z_{m+1} (P(b) = 0, v(b) = V, w(b) = w₀, R₀ = √μV) to the flip of Z_{m+2}.
- **`shield_linear`.** Suppose E ≥ q, 0 ≤ P ≤ B and D ≤ D_m on [b, c], D(b) ≥ 0, r ≥ 0 and μB + rD_m ≤ rq. Then **D(t) ≤ D(b)e^{−q(t−b)} + rP(t)** on [b, c].
  - Proof: y = D − rP − D(b)e^{−q(t−b)} satisfies y′ + Ey = P(μP + rD − rE) − rμv² − (E − q)D(b)e^{−q(t−b)} ≤ 0 and y(b) = −rP(b) ≤ 0. The comparison lemma `le_mul_exp_integral_Icc` gives y ≤ 0.
- **`sharp_angle_alg`, `sharp_angle_closed`, `sharp_angle`.** For θ = arctan(P/(√μv)), θ′ = √μv(1 − DP/R²) + μ√μPw²/R². If D ≤ e + rP with e, r ≥ 0, then √μvDP/R² ≤ e/2 + r√μv, because 2√μvP ≤ R² and P² ≤ R². Hence θ′ ≥ (1 − r)√μv − e/2 and
  **(1 − r)√μ ∫_a^b v ≤ π/2 − θ(a) + ½ ∫_a^b e**
  for scalar functions with these derivatives, also when v reaches 0 at the right end (`sharp_angle`, as `tip_angle` in Stage 6).
- **`shielded_exposure`.** Let the step start at a flip, with E ≥ q > 0, D ≥ 0 and P ≥ 0 on [b, c] and the tip negative on [b, c). Take B = R₀ (from `pair_energy`) and D_m = D(b) + μ²V²/q (`shield_cap`). If r ≥ 0 and **μ√μV + r(D(b) + μ²V²/q) ≤ rq**, then
  **(1 − r)√μ ∫_b^c v ≤ π/2 + D(b)/(2q).**
  - Proof: `shield_linear`, then `sharp_angle` with e = D(b)e^{−q(t−b)}, whose integral over [b, c] is ≤ D(b)/q.
  - The least admissible r is r̄ = μ√μV/(q − D_m). At μ = 1/4 and D(b) = 0, r̄ < 1 exactly when q > (1 + √17)V/16 ≈ 0.32V.
- **`shielded_ignition`.** Under the same hypotheses, with r < 1 and fuel w₀ ≥ 0: **w(c) ≤ w₀ exp((π/2 + D(b)/(2q))/((1 − r)√μ)).** Proof: `ahead_le`. The size V of the old tip enters only through the condition on r.
- **`shielded_then_any`.** A shielded step for the tip Z_{m+2} on [a, b] is followed by any interval [b, c] on which Z_{m+2} ≥ 0 and Z_{m+4} ≤ 0. Then **−Z_{m+4}(c) ≤ (G/√μ) u₁ + w₀′**, with G the factor of `shielded_ignition`, u₁ = −Z_{m+3}(a) and w₀′ = −Z_{m+4}(b).
  - The second interval enters through `pair_energy` only, as in `capped_then_any` (§13.2).
  - Unlike `capped_then_any`, the bound has no term (κ/μ)v₁ in the old front.

### 14.2 The instance μ = 1/4

Take r = 1/5, q = 3V/4 and D(b) ≤ V/32.
- **Parameter condition** (`quarter_shield_par`). μ√μV = V/8 and μ²V²/q = V/12, so μ√μV + r(D(b) + μ²V²/q) ≤ V/8 + (V/32 + V/12)/5 = 71V/480 ≤ 72V/480 = rq.
- **Exponent** (`quarter_shield_exp`). D(b)/(2q) ≤ 1/48, so (π/2 + D(b)/(2q))/((1 − r)√μ) ≤ (5/2)(π/2 + 1/48) = 5π/4 + 5/96. The exponent stays symbolic in π; no numerical bound on π is used.
- `shielded_ignition_quarter`: **w(c) ≤ exp(5π/4 + 5/96) w₀ ≈ 53.5 w₀.**
- `shielded_then_any_quarter`: **−Z_{m+4}(c) ≤ 2 exp(5π/4 + 5/96) u₁ + w₀′ ≈ 107 u₁ + w₀′.**
- For comparison, a step without an older wake has factor at most e^{π/(2√μ)} = e^π ≈ 23.1 at μ = 1/4 (Stage 6), and the observed factors are 15–25 (§14.3).

### 14.3 Numerics (evidence only; `numerics/sharp.py`, output `numerics/sharp.out`)

The runs are those of §13.3 (μ = 1/4). For each tip phase (tip site k, from the flip of k − 1 to the flip of k), q is the observed minimum of E over the phase and r̄ = μ√μV/(q − D_m) as in §14.1. A phase is *shielded* when it has the sign hypotheses and r̄ < 1. The sign hypotheses are checked on a grid with a relative tolerance of 10⁻¹².
- **Phases, multi-step runs.** There are 29 tip phases, all with the sign hypotheses, and 15 are shielded.
  - In the order of the phases (S shielded, B not): run A gives SBSBS at both f; run C gives SBSB (f = 10⁻⁴) and SBSBS (f = 10⁻⁶); run D gives S and SBSB; run B gives BB and BBS.
  - So in runs A, C and D every shielded phase is followed by an unshielded one and the other way round.
- **`shield_linear`.** The largest value of (D − D(b)e^{−q(t−b)} − r̄P)/R₀ over the shielded phases is 1.3·10⁻¹⁵ (round-off).
- **`shielded_exposure`, `shielded_ignition`.** X ≤ X̄ and w(c) ≤ w₀e^{X̄} in all 15 shielded phases.
  - In the 12 with r̄ ≤ 0.25, e^{X̄}/e^X = 1.01–3.22.
  - In the 3 with r̄ = 0.44–0.54 it is 21–93.
- **μ = 1/4 instance.** It applies to 11 of the 15 shielded phases. The observed ignition factor w(c)/w₀ is 15.1–24.8, against 53.5.
- **Pairs** (the 29 consecutive pairs of §13.3). `shielded_then_any` with the observed q applies to 10 pairs and the μ = 1/4 instance to 9; in these the first phase is shielded. All 10 were already covered by a Stage 9 instance, so 24 of 29 pairs remain covered. No pair bound is violated.
  - On the 9 pairs covered by the μ = 1/4 instance, the bound is 2.3–6.6 times the observed new tip. The Stage 9 bounds on the same pairs are 125–1,450 times it.
  - The bound is below v₁ in 5 of the 9 (u₁/v₁ ≤ 0.0039). The other 4 are the later pairs of runs A and C: there u₁/v₁ = 0.022–0.026, the bound is 2.3–2.8 v₁ and the observed new tip is 0.42–0.45 v₁.
  - In those 4 pairs the first phase multiplies the fuel by 17.7–18.1 (bound 53.5), and the second step gives new/V = 0.92–1.13, against 1/√μ = 2 in `pair_energy`.
- **Random runs.** 37 tip phases, 27 with the sign hypotheses, 5 shielded; the exposure bound holds in all 5. None of their pairs is covered by either stage.

### 14.4 What is still missing

1. **An a priori shield.** That E ≥ q over the whole step is observed, not derived. The numerics suggest the following mechanism, which is not proved.
   - E of a step is the older wake of the step before. A shielded step drains its older wake down to about rP (`shield_linear`), so the next step has a weak shield. That next step is blocked by its own older wake, which is the wake the shielded step left behind.
   - Nothing large drains that wake during the blocked step, so it is still large in the following step, which it shields.
   - A proof needs a lower bound for that wake over two steps. It decays at the rate of the small site behind it, which is refilled at rate μ·(wake)² and drained by the large site two behind. This is a regress along the comb of alternating large and small sites behind the front.
2. **Contraction.** The μ = 1/4 pair bound is below the old front only when u₁/v₁ is below about 0.009, while the later pairs have 0.022–0.026. The two losses are the constant 53.5 against the observed 18 in the first step, and the factor 1/√μ = 2 of `pair_energy` against the observed new/V ≈ 1 in the second.
3. **Unshielded steps.** Their ignition factor has no a priori bound (Stage 7). In `shielded_then_any` they enter only through `pair_energy`. Along an alternating chain this bounds the front by the fuel every two steps, but iterating it needs item 1 and item 4.
4. **Preheating, Riccati growth, initial transient.** u₁ and w₀′ are the fuel at the start of a step, after it has grown ahead of the front, as in §13.4. The 5 uncovered pairs of runs B and D are unchanged. The Kiselev–Zlatoš question is still open.

### 14.5 Literature note

Two web searches on 2026-12-10 (the inviscid Obukhov dyadic model in the critical space; the Kiselev–Zlatoš H^α question) returned the sources of §1 and §13.5 and older dyadic-model papers. The two new hits were checked on their arXiv pages: Zhang, arXiv:2609.21312, treats the viscous Katz–Pavlović model and mentions the Obukhov model only through Palasek's work; Iwabuchi, arXiv:2603.28139, treats SQG in a critical Besov space. Neither treats the inviscid Obukhov model in H^α. Nothing on shielded steps or older wakes was found. This note does not establish novelty.

## 15. Stage 11 (2026-12-10): long chains, negative exposure and critical fuel (Lean: `Obukhov/Tail.lean`)

**Outcome.** Stage 11 has three findings, one in Lean and two in the numerics.
- **Seen numerically: the shield of Stage 10 is a transient.** Long chains of tip phases were run: 40 sites, μ = 1/4, seven data, 214 tip phases. Only 6 phases are shielded, and all of them come in the first five phases after a boundary older wake. Settled fronts are unshielded, and their older wake starts at 0.5–0.6 of R₀. So the clean, capped and shielded hypotheses of Stages 8–10 do not hold on settled fronts.
- **Proved (Lean).** A site can grow only through the time the site behind it spends negative.
  - Write T_j(z) = Σ_{k≥j} μ^{k−j} z_k² and x⁻ = max(−x, 0). Then T_j(Z(t)) ≤ T_j(Z(0)) exp(2∫₀ᵗ (Z_{j−1})⁻) (`tail_growth`).
  - If every site has negative exposure ∫₀ᵀ (Z_j)⁻ ≤ C and μ < 1, then ‖Z(t)‖² ≤ (1 + e^{2C}/(1 − μ))‖Z(0)‖² on [0, T] (`norm_sq_le_of_exposure`).
  - So a blow-up needs negative exposures that are unbounded in j.
- **Seen numerically: the bound is nearly sharp at flips, and fuel decides.**
  - At the flip of site j the bound gives V_{j+1} ≤ √T_{j+1}(Z(0)) e^{C_j}, where C_j is the whole negative exposure of site j. This is within 3–31% of the observed new tip on the 40-site chains.
  - C_j splits into three parts: preheat (site j is fuel), ignition (site j is the site ahead of the tip) and tip. The ignition and tip parts together stay between 4.95 and 5.73 in every run.
  - The preheat part settles for geometric fuel, which lies in H^s for some s > α. It grows along the chain for power-law fuel f_k ∝ (k + 1)^{−p}, which lies in H^α only.
  - For power-law fuel the front-to-fuel ratio grows about linearly in the site index, up to 300 sites. For p < 1 the front amplitude itself grows: for p = 0.6, the critical norm at the flips rises from 0.31 to 0.55 between sites 57 and 294. No blow-up appeared.
- **Not proved.**
  - No bound on C_j. The numerics suggest that for critical power-law fuel no bound on C_j uniform in j holds. The criterion needs less, namely a bound on ∫₀ᵀ (Z_j)⁻ for each finite T (§15.4).
  - Mark's independent branches, reviewed in `reviews/2026-12-10-barrier-branches.md` and not merged here, prove global existence when nonnegative coordinates occur arbitrarily far out, or when deep cubic valleys do. Power-law fuel has neither.
  - The Kiselev–Zlatoš question is still open.

After this stage: 16 Lean files, `lake --wfail build` 2553 jobs, audit 455 theorem declarations (109 required),
log `verification/2026-12-10-cloud-container-tail.log`.

### 15.1 Results (all in Lean)

Here T_j(z) = Σ_{k≥j} μ^{k−j} z_k² (the weights `tailWt` of `Obukhov/Lyapunov.lean`) and x⁻ = max(−x, 0). There are no sign hypotheses.
- **`sq_le_tail`.** z_j² ≤ T_j(z).
- **`tail_growth`.** For a solution on [0, T] with 0 ≤ μ ≤ 1 and j ≥ 1: **T_j(Z(t)) ≤ T_j(Z(0)) exp(2∫₀ᵗ (Z_{j−1})⁻).**
  - Proof: d/dt T_j = −2Z_{j−1}Z_j² (`tail_energy_deriv`, Stage 5), which is ≤ 2(Z_{j−1})⁻ T_j. Then apply the comparison lemma `le_mul_exp_integral_Icc` to the clamped path.
- **`site_exposure_bound`.** **Z_j(t)² ≤ T_j(Z(0)) exp(2∫₀ᵗ (Z_{j−1})⁻).** At the flip t_j of a tip Z_j, this bounds the new tip Z_{j+1}(t_j) by the initial tail ahead of it and by the whole negative exposure of the old tip.
- **`geom_sum_mul_one_sub`, `geom_sum_le_inv`, `sum_tailWt_le`, `sum_tail_le`.** For 0 ≤ μ < 1, **Σ_{j<N} T_j(z) ≤ ‖z‖²/(1 − μ)**, since every z_k² is counted with weights Σ_i μ^i ≤ 1/(1 − μ).
- **`norm_sq_le_of_exposure`.** Let 0 ≤ μ < 1, and let ∫₀ᵀ (Z_j)⁻ ≤ C for every j. Then **‖Z(t)‖² ≤ (1 + e^{2C}/(1 − μ))‖Z(0)‖²** on [0, T].
  - Proof: site 0 is bounded by ‖Z(0)‖² (`site_bound`). Every site j ≥ 1 is bounded by e^{2C} T_j(Z(0)). Then sum with `sum_tail_le`.
  - In words: the critical norm can grow without bound near a time T only if the negative exposures ∫₀ᵀ (Z_j)⁻ are unbounded in j.
  - The statement is elementary. It is the Stage 5 flux identity combined with Grönwall's inequality, and it is not claimed as new.

### 15.2 Numerics: 40-site chains (evidence only; `numerics/chain.py`, output `numerics/chain.out`)

The data, with μ = 1/4, a unit tip and fuel −f_k on all sites ahead of the tip, f₀ = 10⁻²:
- **Fuel.** Geometric fuel f_k = f₀ρ^i with ρ = 0.5, 0.7, 0.85, and power-law fuel f_k = f₀(i + 1)^{−p} with p = 0.6, 1.0. Here i counts the fuel sites.
- **Starts.** Start D has no wake behind the tip (tip at site 4). Start A puts an older wake 30 at site 0 (tip at site 2).
- Each run stops when site 34 flips. Phase quantities are as in `sharp.py` (§14.3), with L, G as in the angle identity √μX = π/2 + L − G (checked to 1.3·10⁻⁹).

Results:
- **Shield.** 6 of the 214 tip phases are shielded: sites 3, 5 and 7 of both A runs. None of the last 10 phases of any run is shielded.
- **Settled fronts.** Five runs settle to a uniform unshielded front (D with ρ = 0.7, 0.85, p = 0.6, 1.0; A with p = 1.0). Over their last 10 phases:

  | quantity | settled range |
  |---|---|
  | q/V | 0.135–0.144 |
  | D(b)/R₀ | 0.51–0.61 |
  | max D/R over the phase | 0.71–0.81 |
  | R(c)/R₀ | 0.42–0.51 |
  | √μX | 1.30–1.54 |
  | L | 0.32–0.46 |
  | G | 0.48–0.60 |
  | e^X | 13–22 |
  | V/f (tip over its own initial fuel) | 196–230 |
  | duration·V | 4.5–6.2 |

  The other two runs (D with ρ = 0.5, A with ρ = 0.7) still alternate between two kinds of phases at site 34, with D(b)/R₀ from 0.38 to 1.1 and max D/R up to 1.85.
- **Tail bound.** `tail_growth` holds on the solver grids of all 207 tabulated sites. The largest ratio of T_{j+1}(Z(t)) to its bound is 1 + 4·10⁻¹⁶. At the flips, the bound √T_{j+1}(Z(0)) e^{C_j} is 1.034–1.305 times the new tip.
- **Exposure.** Over the last 10 sites of each run, C_j = 5.33–5.76, split as follows.
  - Preheat: 0.022–0.18 for geometric fuel, 0.33–0.59 for power-law fuel.
  - Ignition: 1.94–2.39.
  - Tip: 2.59–3.78.
  - Ignition and tip together: 4.98–5.73.
  - For power-law fuel the preheat part grows by 0.014–0.017 per site.

### 15.3 Numerics: critical fuel on 200–300 sites (evidence only; `numerics/critical.py`, outputs `numerics/critical_*.out`)

The runs use start D, μ = 1/4 and f₀ = 10⁻². Each stops when site K − 6 flips. V is the tip at the start of its phase, f its initial fuel, and τ_j = 1/((1 − μ)f_j) the Riccati time of that fuel. b is the start of the phase.

| run | V/f at sites 50 / 100 / last | slope of V/f per site, last window | preheat part of C_j, last | b/τ, last | V, min → last | time at last flip |
|---|---|---|---|---|---|---|
| geometric ρ = 0.95, K = 200 | 229 / 230 / 230 | 0.0000 | 0.50 | 0.29 | decays to 1.4·10⁻⁴ | 6.7·10⁵ |
| power p = 1.0, K = 300 | 244 / 371 / 990 | 3.35 | 2.53 | 0.84 | 0.0341 (levelling off) | 3.3·10⁴ |
| power p = 0.75, K = 200 | 262 / 423 / 807 | 4.33 | 2.27 | 0.81 | 0.137 (site 86) → 0.158 | 5.5·10³ |
| power p = 0.6, K = 300 | 277 / 470 / 1513 | 5.70 | 3.10 | 0.89 | 0.277 (site 57) → 0.504 | 3.6·10³ |

- **Ignition and tip parts.** Their sum is 4.95–5.04 over the last 20 sites of every run. The growth of C_j is in the preheat part.
- **Critical norm at the flips.** For p = 0.6 it rises from 0.307 (site 57) to 0.550 (site 294). For p = 0.75 it rises from 0.161 to 0.182.
- **Accuracy of the bound.** For power-law fuel the bound √T_{j+1}(Z(0))e^{C_j} loses more along the chain, reaching 1.98–2.45 times the new tip at the last sites.
- **Reading, a heuristic and not proved.** The front reaches site j at a growing fraction of the Riccati time of its fuel, so the fuel ahead is preheated more and more, while the ignition and tip parts of the exposure stay fixed. This fits the Stage 4 observation that the front is a roughly fixed multiple of the Riccati-grown fuel (§8). With geometric fuel (ρ = 0.95) the front reaches each site at a fixed fraction (about 0.29) of that time.
- **Linear growth.** For p < 1, if V/f keeps growing linearly, then V grows like j^{1−p}, and the arrival times grow like j^p. That would mean unbounded growth of the critical norm in infinite time, not a finite-time blow-up. The runs reach only 300 sites, so this is an extrapolation.
- **Reproducibility.** Each run takes 1.5–3.6 minutes. A second run reproduced all four outputs and `chain.out` byte for byte.

### 15.4 What is still missing

1. **A bound on the negative exposure C_j.** `norm_sq_le_of_exposure` reduces global regularity on [0, T] to a bound on the exposures up to T.
   - For geometric fuel, the numerics show C_j bounded.
   - For power-law fuel, they show the preheat part growing without visible saturation up to site 294.
   - So a proof for power-law data cannot rest on a bound on C_j uniform in j. The criterion needs less: for each finite T, a bound on ∫₀ᵀ (Z_j)⁻ uniform in j.
   - In the runs, the front reaches site j only after 0.3–0.9 of the Riccati time 1/((1 − μ)f_j), which tends to infinity with j. So on [0, T] only finitely many sites have been passed, and a far site has exposure about f_j T plus its preheating.
2. **Settled fronts are not covered by any Lean step bound.**
   - Their older wake starts at 0.5–0.6 R₀. Stage 8 needs at most 0.01 R₀ and Stage 9 caps it at 0.15 R₀; Stage 10 needs a shield, and they have none.
   - The tip part of C_j is X = (π/2 + L − G)/√μ (angle identity), so it is bounded once the angle loss L ≈ 0.3–0.5 is.
   - The Lean bounds control L only through ∫(Z_{k−1})⁺ (Stage 6) or under the cap and shield hypotheses.
3. **The H^α question.** The remaining class is data that are eventually strictly negative without deep valleys (see the review of the barrier branches). Power-law fuel is the model case. The numerics here show global existence with a growing front-to-fuel ratio, which is evidence only.

### 15.5 Literature note

No new search was made for this stage. The tail bound is a direct consequence of the Stage 5 identity and Grönwall's inequality, and is not claimed as new. For the barrier branches, Kiselev–Zlatoš (arXiv:math/0507129) was checked on its arXiv PDF: Proposition 2.2 gives sign preservation, and §4 uses infinitely many sign barriers for random H^s data with s > 1. The details are in `reviews/2026-12-10-barrier-branches.md`.

> The sections from "Stage 10 independent extension" through "Relative physical tail at the remaining-time scale" come from Mark's branch `research/R003-relative-terminal-tail-dot` (commits `a74469d` to `6af7139`, written with GPT). They build on Stage 10, not on Stage 11, and were merged into this branch on 2026-12-11 without changes.

## Stage 10 independent extension: arbitrarily high nonnegative shells

For the rescaled inviscid system `Z′ = F_μ(Z)`, with `0 < μ ≤ 1`, suppose
`Z(0) ∈ ℓ²` and for every `N` there is a `K ≥ N` with `Z_K(0) ≥ 0`.
Then a unique solution exists for all nonnegative times. The Lean statements are
`barrier_exists_on`, `barrier_global`, `barrier_global_unique`, and
`obukhov_KZ_global_nonneg_shells` (the original critical-space solution notion).

Fix a finite horizon and take a sufficiently high nonnegative shell. Its sign
persists, so the boundary cannot increase the unweighted critical tail norm.
A small-tail bootstrap and conservation of geometrically weighted energy control
the tail and finite head respectively. Both estimates work for the radial cutoff,
which can then be removed; finite-horizon solutions agree by uniqueness.

This extends global existence beyond uniformly bounded negative runs, but does not
recover their time-uniform bound. Any finite-time blow-up must start with an
eventually strictly negative tail. Mere eventual strict negativity is not a
sufficient condition for blow-up; the general critical-space question is open.
The sign-barrier mechanism is related to Kiselev–Zlatoš,
[arXiv:math/0507129, §4](https://arxiv.org/html/math/0507129); no priority claim is made.

### Strictly negative tails with deep cubic valleys

`cubic_valleys_global` gives global existence and uniqueness for critical data
with the following property: for every positive ε and every shell threshold N,
there is a shell k ≥ N whose right neighbor is negative and for which
`−Z_k(0) ≤ ε (−Z_{k+1}(0))³`. This can hold with every initial coordinate
strictly negative. `strictNegativeValleyDatum` is an explicit ℓ² example,
with even magnitudes `(j+1)⁻⁴` and odd magnitudes `(j+1)⁻¹`.

The shallow negative sites cross zero on an arbitrarily short local existence
interval. The high nonnegative shells persist, so the barrier theorem applies
upon restarting. This formalizes the cubic-depth criterion, not the stronger
quadratic-depth variant or general strictly negative tails.

### Exposure continuation and quadratic valleys

The two new Lean modules have independent interfaces. `ExposureContinuation.lean`
proves that, for a solution on a half-open finite interval `[0,T)`, uniform boundedness
of the integrated negative part of the solution on arbitrarily high shells suffices
to bound the critical norm and extend the solution beyond `T`. Conversely, if the
critical norm is unbounded, all sufficiently high shells must attain integrated
negative amplitude greater than `log(1/(T a_(k+1)))` before `T`, where
`a_(k+1)` is the negative part of the right neighbor's initial coordinate.

`QuadraticValley.lean` gives a separate sufficient condition for global regularity.
Write `a = −Z_(k+1)(0) > 0`. For every positive tolerance and arbitrarily high
shells `k`, require the negative depth at `k` to be at most that tolerance
times `a²`, and the absolute values of the initial tail starting at `k` to
be bounded by one fixed multiple of `a`. Such valleys form permanent
nonnegative shells during local existence, and the barrier theorem then applies.
The explicit datum with even magnitudes `(j+1)⁻³` and odd magnitudes `(j+1)⁻¹`
satisfies the quadratic condition but not the earlier cubic condition. The two
sufficient conditions do not need to be globally nested.

The critical endpoint for arbitrary data is not proved. In particular, there
is no proof here that general strictly negative tails have bounded exposure
on arbitrarily high shells.

### Exposure windows

`ExposureWindows.lean` checks the finite-window growth and logarithmic charge
lemmas. The [paper note](notes/ExposureWindows.md) uses these estimates to derive
a weighted-logarithm summability requirement for finite-time blow-up, and gives
a sparse-dip example that fails both valley criteria. It also records an estimate
for tails that stay strictly negative. The first-hit construction, its convergence to the terminal time, and the
infinite summation are now checked in `ExposureSummability.lean`.
`weighted_log_summable_of_unbounded` proves the necessary condition and
`extend_of_weighted_log_nonsummable` proves actual extension past the proposed
finite endpoint when the series diverges. The sparse-dip example and permanently
negative-tail estimate in the note remain paper proofs.
This does not settle ordinary power-law negative tails or the critical endpoint.

### Stronger sign-independent exposure obstruction

A signed linear moment gives a uniform bound on the proper spacetime integrals
of the energy with weights `q^(2k)`, for `0 < q < 1` and `q³ < μ`.
This estimate does not assume anything about sign changes. Summing over
the disjoint first-hit windows yields
`moment_weight_log_summable_of_unbounded`: at a proposed finite blow-up time
`T`, the series with terms `q^k log(1/(T a_(k+1)))` must converge for every
admissible `q`, where `a_(k+1)` is the initial negative part at shell `k+1`.
The contrapositive `extend_of_moment_weight_log_nonsummable` gives actual
continuation beyond `T` if a single such series diverges. For `0 < μ < 1`,
weights can be chosen strictly larger than the earlier `√μ`.

The [paper note](notes/WeightedTailMoment.md) also records the endpoint,
the squared-window bound, and an explicit separating datum. Those three
refinements are not Lean-checked here. Ordinary power-law negative tails
still satisfy the necessary summability condition, so the general critical
regularity question remains open.

### Verified full geometric endpoint weight and flip preheating

At `q³ = μ`, the signed moment controls a discrete gradient instead of the
unmodified spacetime sum. A pointwise bound alone gives the weaker weights
`q^k/√(k+1)`. To remove the denominator, compare the weighted negative part
at shell k to that at shell k+1 plus the absolute discrete gradient. On its
first-hit window, the successor's unweighted exposure is at most one,
which incurs only the summable cost `q^(k+1)`. Summation over disjoint
windows therefore gives the full endpoint geometric weight `q^k` for
`endpoint_geometric_log_summable_of_unbounded`. Its contrapositive extends
the critical solution past the proposed finite time if this series diverges.

`PreheatingBarrier.lean` verifies a separate sharp finite-horizon comparison.
Behind a nonnegative shell, if all initial downstream negative parts are
bounded by M, then throughout the proper Riccati interval they are bounded
by `M/(1-Mt)`. On a putative unbounded solution ending at T, a nonnegative
boundary at any time s<T therefore forces downstream negative amplitude
at that time exceeding each M for which `M(T-s)<1`. This is a necessary
preheating condition, not proof that its amplitude cannot be achieved.

These statements still leave ordinary polynomial negative tails open.

### Verified moving-window and algebraic-tail constraints

The geometric tail-energy estimate keeps the entire critical squared norm at
least two shells ahead uniformly small on sufficiently late unit first-hit
windows: it is at most exp(2)/(1−μ) times that initial tail's squared norm
(`FrozenAheadTail.lean`). If the current
shell turns nonnegative in that window, the inverse-remaining-time lower
bound must be carried by the immediate successor. Its negative part decreases
after that sign change, so over the post-flip remainder of the window the
time to the proposed terminal horizon cannot shrink by more than a factor of
two. These statements are verified in `FrozenAhead.lean`,
`LocalizedPreheating.lean`, and `FrontierWindowTiming.lean`.

The signed pair angle gives a distinct older-shell constraint. It applies even
with a flip of the intermediate shell, charging absolute rather than negative
exposure in the general case. Combining its variable-threshold charge with the
earlier disjoint own-shell interval, `OlderExposureAsymptotic.lean` proves that
for each C below `1 + 2√μ`, each sufficiently high shell must acquire absolute
exposure at least C times its tail logarithmic envelope before the proposed
finite blow-up time. Neither a lone active tip nor a blanket use of the forward
shielding estimate captures this older-shell contribution.

`TailPersistence.lean` verifies that strictly negative power-law tails remain
eventually negative on each compact interval where the solution exists. This
does not give a bound uniform at a finite maximal endpoint. The undamped
comparison system (not Obukhov) fails to remain a continuous ℓ² curve through
time 12 for an exact reciprocal algebraic datum, as checked in
`UndampedMajorant.lean`. Consequently the quadratic sink cannot simply be
dropped in a global upper-bound argument. The separate verified
`ThresholdQuadratic.lean` allows a fixed sufficiently small quadratic valley
ratio and gives an example outside the earlier vanishing-ratio class.

The endpoint for arbitrary critical data remains open; the new late-window
constraints do not preclude time windows of summable lengths.

### Type-I exclusion: a faster rate is necessary

For a critical solution on a proposed finite interval [0,T) with 0<μ<1,
a Type-I bound on the negative part means that (T−t)(−Z_k(t))_+ is bounded
uniformly in k for all times sufficiently near T. The checked
`TypeIExclusion.lean` shows that such a bound precludes an unbounded critical
norm; with the same bound on the full interval, the theorem directly gives
proper continuation beyond T. Thus any finite-time unboundedness violates
every Type-I bound arbitrarily near T. The argument compares logarithmic
charges on first-hit windows with the fixed physical-energy shell scale:
a Type-I bound would force remaining times to decrease faster than that
physical scale permits. It does not rule out faster blow-up.

`ColdBackwardProfile.lean` checks an exact local backwards profile
supported on a cold-ahead two-sided lattice, with arbitrarily many
old active shells. It saturates the local older-shell charge ratio
and is explicitly not in ℓ². It is not a counterexample to the half-line
critical problem; it illustrates why bounded-depth local constraints alone
do not close the argument. `TerminalLogBounds.lean` checks separately the
proper log clock and a finite logarithmic sum inequality for the next
time-rate refinement; it does not assert that refinement by itself.

### Quantitative log-log growth and cold tails at diverging thresholds

For putative finite-time unboundedness, Lean now excludes even a near-terminal
upper envelope
`(T-t)(-Z_k(t))_+ ≤ c log(1 + max(0,-log(T-t))) + B`
uniformly in k, whenever `c·(-log(√μ)) < 1/2` and B is any finite constant.
The proof sums the first-hit window costs; square-summability of the initial
seeds yields an n-log-n lower bound via the logarithm tangent inequality.
Physical shell energy bounds the latest remaining-time logarithm by an
affine function of n. Comparing the leading coefficients gives
`half_le_loglog_coefficient_of_unbounded`; the near-terminal statement is
`exists_loglog_negPart_violation`. In particular the necessary coefficient
is at least `1/|log μ|` for 0<μ<1.

Separately, `SlowVariableFront.lean` uses a constructive slowly diverging
sequence of exposure thresholds derived from the initial tail mass.
It proves existence and strict ordering of their first-hit times on a
putative singular trajectory, convergence to T, and a uniform bound on
the unweighted critical norm ahead of the moving frontier in terms of a
summable weighted initial tail. Thus the entire ahead tail vanishes along
these windows even as the hit thresholds diverge. There is still no bound
ruling out the corresponding growth behind that frontier.

### Full logarithmic rate obstruction and finite preactivation flux

Retaining the duration inside the single-window logarithm strengthens the
time-rate condition. At a putative finite blow-up time T, any uniform
near-terminal upper envelope
`(T-t)(-Z_k(t))_+ ≤ c·(-log(T-t)) + B`
with nonnegative c must have `c·(-log(√μ)) > 1` for any fixed B.
In particular the envelope is violated arbitrarily late even at the exact
coefficient 2/|log μ|. The strict refinement retains the diverging initial
seed cost in each window and a logarithmic deficit in the affine upper
clock, as checked in `CriticalLogExclusion.lean`. This does not give a
strictly larger lower bound on the asymptotic ratio, since the excess may
be lower order. The result still does not assert global regularity.

With the slow variable first-hit thresholds, `FrozenAheadFlux.lean`
also proves finite total outgoing flux before the first hits, with no
geometric damping factor in the sum over moving shell indices. The
positive flux sum is bounded by the weighted initial tail mass times
`1/(1−μ)`. This controls flux out of the moving prefix, not production
inside that prefix.

### Active-window constraints and reduction to late production

`JointOlderSpike.lean` strengthens the older charge to two simultaneous
large shell amplitudes at a proper time in each sufficiently late selected
window. It allows the intermediate shell to flip. The cold-right budget
in `ColdRightLiouville.lean` and `ColdRightNormalization.lean` bounds active
mass at physically saturated normalizations; those normalizations cannot
persist along growing cold windows. Neither rules out subphysical growth.

`PrefixProduction.lean` checks the signed critical prefix balance. The
summable preactivation flux is one part. A uniform bound on proper finite
partial sums of **late positive cubic production** is sufficient for a
uniform critical norm bound under the verified variable first-hit setup,
without requiring a fixed tail to stay negative for all late times. The
dynamics have not yet been shown to force that late production bound.

`RelativePhysicalEnergy.lean` verifies cancellation of the pure cubic term
in relative geometric energy. The absolute derivative bound depends on
the amplitude of only one of the two proper reference solutions, making
it usable backwards as well as forwards. The implication for terminal
traces is not asserted by this module.

### Exact terminal-trace continuation criterion

Each fixed coordinate is Lipschitz all the way to a finite open endpoint.
The geometric physical energy is conserved at proper times; the terminal
coordinate trace always has finite physical energy, which is at most
that conserved value. It converges strongly in the physical norm exactly
when equality holds (no energy defect).

`extend_of_terminal_trace_no_defect` proves continuation past the endpoint
if the unweighted terminal trace is in critical ℓ² and there is no
physical energy defect. The argument constructs a backward local
critical solution from the trace and uses the absolute relative physical
energy bound to identify it with the preterminal solution. There is no
sign restriction. Neither terminal condition has been obtained in general.

`TerminalDefectFlux.lean` identifies the defect exactly: first take the
proper-time limit of the cumulative signed physical outward flux through
shell m, then send m to infinity. The result is the initial physical
energy minus the squared physical norm of the terminal coordinate trace.
This identity alone does not show that the defect vanishes.

### Bounded terminal traces and the negative energy defect

The terminal continuation module now needs only a uniform bound on the
unweighted terminal coordinates (not ℓ² as a separate hypothesis) in
addition to full terminal physical energy. Uniform short-time ℓ² flows
for finite terminal truncations provide bounded comparison solutions,
and backward relative energy passes their coordinate bound to the actual
solution. The actual critical norm then obeys a linear Grönwall bound.

The positive physical component always converges strongly, so a defect
can only occur in the negative component. Independently,
`TerminalDefectExposure.lean` shows that positive defect would force,
after every fixed proper time, exposure on all sufficiently remote shells
above `(m+1)|log μ|/2+B` for every fixed B. Equivalently, a cofinal
critical linear cap, even with an additive constant, forces zero defect.
`TerminalLateExposure.lean` gives the all-sign squared-summability bound
on terminal coordinates after discounting post-activation exposure.
These necessary conditions do not themselves give an unconditional bound
on that exposure or establish global regularity.

The exact terminal flux can be taken to use two **negative** adjacent
shell amplitudes only. Mixed-sign transfer has a finite total budget,
and the high-shell pure-positive boundary transfer tends to zero.
Accordingly a uniform bound on total finite-prefix pure-negative physical
transfer forces no defect. Separately, on the moving cold front, any
positive defect implies that post-activation caps `C_n` must satisfy
`∑ exp((N+n+1)|log μ|−2 C_n) < ∞`. This obstruction takes account of
the summable initial seed budget rather than only comparing linear rates.
These statements do not rule out a pure-negative cascade with those
large exposures, nor an unbounded terminal coordinate trace.

### Physical occupation and exposure time

Write r=√μ and M for the conserved physical norm. The proper-time
integral of the fourth power of the physical negative amplitude in shell
j≥3 is at most `r^j M³(5+r)/r`. A time-reversed solution gives the same
bound for the positive part. The proof exploits the one-switch bound on
physical suffix flux and integrates the adjacent shell equation against
the squared negative physical amplitude.

Hölder turns this into a lower bound of order `r^j J^(4/3)` on the
duration required to accumulate negative exposure J; this includes any
proper interval, regardless of the signs elsewhere. An upper clock on
cofinally many actual first-hit windows that is small enough to cap their
exposure by the critical linear threshold therefore forces zero physical
defect. The flux capacity also bounds from below the time needed to move
a macroscopic physical energy amount across a shell. Finally, vanishing
integrated negative physical cubic quantities on a cofinal sequence of
adjacent pairs suffice for no defect, without requiring a sum over every
shell. The estimates still allow prolonged subphysical preheating.

### The macroscopic physical front

Weighted Cauchy and the all-sign fourth-power bound imply a proper-time
integral of the squared physical suffix of order `r^j`. If a physical
defect D>0 occurs, every far suffix reaches every fixed level in (0,D).
Such a suffix cannot drop below that level after its first crossing:
before the boundary shell flips the suffix grows, and after it flips
the suffix decreases only to its terminal value, at least D.

The first crossing therefore has remaining time bounded both above and
below by constants times `r^j`. The lower bound is flux capacity, the
upper bound comes from the squared suffix occupation. This pins down
the macroscopic front only. The earlier subphysical exposure can take
polynomially many units of that geometric time scale and is not bounded
above by these conclusions.

After the macroscopic front crosses shell i, the remaining negative
exposure on any shell j≥i is at most a constant times `r^(−3(j−i)/4)`,
in the exact fourth-power form of
`exposure_after_macroscopic_level_fourth`. In particular a positive
defect cannot earn its necessary linear high-shell exposure after a
macroscopic crossing only a fixed number of shells to the left.

`physical_defect_logarithmic_preheat_lead` makes the separation explicit.
Write `L_j=(j+4)|log μ|/2` and `r=√μ`. For a positive defect, any fixed
positive level no larger than the defect, and any ε>0, there is a
constant K>0 such that every distant shell `j+3` has either accumulated
more than `(1−ε)L_j` by the time the physical suffix at shell `i+3`
is at that level, or
`j−i ≥ [4 log(ε L_j)−log K]/[3|log r|]` (for `i≤j`).
This necessary precursor is not a proof that the precursor cannot occur.

The comparable-successor part of the exposure admits a separate cubic
bound, with time exponent 2/3 rather than 3/4. It uses the continuous
cap `min((-Z_k)_+, |Z_(k+1)|/ε)` and the exact one-switch physical flux
budget; the complementary term is precisely excess exposure when the
successor is depleted. On a common interval of relative depletion,
`DepletedAngles.lean` charges exposure to the shell two places older
and iterates with both sharp initial angle costs and an endpoint
fourth-power budget. It does not assume that an actual solution stays in
such a simultaneous window.

### No physical energy loss at finite endpoints

`no_physical_terminal_defect` rules out a drop in physical energy at a
finite endpoint of any critical preterminal solution, without sign
assumptions on the initial data. Under a hypothetical positive defect, the
physical suffix occupation bound forces a fixed cold cone. In that cone
the relevant predecessor shells remain negative through the midpoint of
each proper-horizon window. The shell equation and **weighted**
Cauchy–Schwarz use the exact physical flux to improve the normalized tail
envelope `C` to a constant times `C^(3/4)`. Outside the cone, conservation
of physical energy bounds the same envelope.

The normalized supremum is finite for each shortened proper horizon.
Closing its sublinear feedback gives a bound independent of that horizon.
Passing to the actual endpoint yields a Type-I coordinate bound, so the
verified Type-I exclusion gives a continuation, contradicting positive
physical defect. This proves strong physical convergence. Combining it
with the previous bounded-trace continuation theorem shows that **bounded
unweighted terminal shell values alone imply continuation**. This does
not yet eliminate an unbounded terminal coordinate trace; arbitrary
critical global regularity remains unresolved.

Separately, the regularized angular estimate keeps one bounded angle
even when the successor repeatedly moves between comparable and depleted
phases. Its penalty is the actual net outward physical suffix change.
Optimizing the regularization gives the cubic excess bound in
`RegularizedAngleCube.lean`.

The same proper-horizon feedback also rules out a permanently nonpositive
high-shell suffix, without assuming a defect. The negative suffix itself
supplies the cold signs, and the finite set of lower shells is controlled
by physical conservation. A terminal trace that is nonpositive at every
sufficiently high shell therefore permits continuation. Indeed, strict
positivity at any proper time survives to that shell's terminal limit.
The checked `terminal_trace_and_sign_flip_obstruction` combines this
with bounded-trace continuation: any nonextendible trajectory must have
unbounded terminal coordinates and arbitrarily remote sign changes after
every proper time, despite strong physical convergence.

### Positive exposure and mixed terminal signs

The all-sign recurrence retains the signed boundary change of the
intermediate shell and charges absolute physical flux locally. The
one-switch law bounds that flux using the local suffix maximum minus the
mean of its two endpoint values. At a positive local maximum of a
proper-horizon normalized suffix, the dimensionless negative amplitude
of its predecessor must be at least one.

A uniform bound on the time integral of the **positive** coordinate of
each shell over the first three quarters of its remaining lifespan is
sufficient for continuation. An averaging argument chooses a separate
integration endpoint for each shell; Grönwall from the positive
exposure estimate compares the current suffix to its future average.
The resulting proper-horizon feedback is sublinear even with arbitrary
signs. Thus a breakdown would violate Type I in both signs (not
necessarily simultaneously). It would also require terminal coordinates
unbounded **from above**, since bounded positive terminal values impose
a uniform positive bound on a short proper interval, regardless of
the negative terminal values. None of these criteria is assumed
automatic for arbitrary critical data.

Two additional local results keep finer information around a flip.
The exact post-flip angle balance tracks the endpoint angles, signed
older-shell contribution and successor leakage through the first zero.
With no physical defect, any sufficiently distant upward crossing of a
fixed positive normalized terminal-suffix threshold requires a positive
terminal shell two places earlier.

The unbounded positive-exposure windows in a nonextendible trajectory
must occur arbitrarily far out, on shells that were still negative at
any prescribed earlier proper time.

The all-sign recurrence also gives a negative-exposure age criterion,
using an averaging window *before* the observation time. More strongly,
the positive-after or negative-before budget can vary with time and
shell: at each observation time and each boundary shell, if either is
bounded by the same fixed constant, the feedback still closes.
Consequently a nonextendible solution would exhibit arbitrarily large
negative exposure before a proper time u and arbitrarily large positive
exposure after u **on the same shell**, within
`[max(s,2u−T),u]` and `[u,(u+T)/2]` respectively for any prescribed
proper s. These shells can be chosen arbitrarily far out, and are still
negative at s. This is a necessary condition, not an assertion that
such a cascade exists or has been excluded.

Each such two-sided remote flip also forces large time-normalized
quadratic pressure from its successor on the same window:
`μ(b−a) ∫_a^b Z_(j+1)^2` must be large. At the central zero, the sign
of the predecessor decides whether the negative or positive lobe cannot
be created by the predecessor interaction. This estimate follows by
integrating the actual shell equation on that lobe; it does not imply a
lower bound on the successor's integral of absolute amplitude, since a
narrow pressure pulse is possible.

At the zero of the charged shell, its weighted ahead tail must already
be large: one sign lobe is controlled by the frozen suffix at the zero,
because the predecessor has the appropriate sign on that half-window.
This controls instantaneous full weighted ahead mass, whether or not
the immediate successor carries most of it.

In the opposite direction, the exact integrating factor of the older
shell controls the central square occupation by signed **linear**
exposure in the leading and trailing margins, and by the two signed
exposures of the second predecessor. Consequently a nonextendible
trajectory forces arbitrarily large linear exposure in one of those
four upstream loads on a slightly wider age window. This does not
exclude repeated upstream propagation; in particular a one-sided bound
or a mere assertion about the ordering of adjacent flip times is not a
general global regularity argument.

The two-sided obstruction also holds at a point that captures at least
half the entire proper-horizon cone supremum, with an arbitrarily high
boundary-shell index. At an interior time `u`, set `A = S-u` for the
shortened horizon `S < T`. A bounded negative dose in `[u-A,u]` **or**
bounded positive dose in `[u,u+A/2]` gives a pointwise bound
`12 exp(2K) C^(3/4)/(μ(1-μ))`, where `C` bounds the proper cone.
Thus near a large cone supremum both doses must grow at least
logarithmically; the large doses cannot be confined to unrelated
nonmaximal points.

A separate exact upstream estimate tests the predecessor equation with
`1/(|Z_(k+1)| + ε)`. The weighted square occupation of shell `k+2`
is bounded by the two endpoint logarithms of its predecessor and by the
integrated absolute amplitude of shell `k`, without any ordering or
sign-switch assumptions. This avoids the earlier exponential dependence
of the integrating-factor estimate. It provides an input for quantitative
upstream propagation, not a contradiction by itself.

An angular comparison settles one specific first-hit ordering. When a
negative-to-positive flip has a nonpositive predecessor and a strictly
negative successor at the zero, a pre-flip negative dose greater than
two on the flipping shell forces the successor's unit negative-exposure
first hit strictly before the zero. This comparison does not impose
this ordering on flips with other neighboring signs.

The log-weighted inequality yields a polynomial bound between actual
shells. If `[a,c]` sits within `[l,b]` with margins at least `δ > 0`,
write `H = ∫_[a,c] |Z_(k+2)|` and `E_i = ∫_[l,b] |Z_(k+2-i)|`.
Then
`μ H² ≤ E_1 (1+(c-a)/δ) (2 log 2 + E_2)`.
For fixed window shape, large central exposure therefore forces a
comparable (not merely logarithmically large) exposure on at least one
of the two older shells. The bound is on absolute exposure and does
not establish that both polarities persist along such an upstream chain.

A positive proper cone supremum is attained in both time and shell
index. For nonextendible trajectories the two signed doses can be
selected at an **exact** remote maximum. If the maximum size is `C`
at suffix `j+1` and time `u`, with `A=S-u`, then
`1 ≤ A(-Z_j(u)) ≤ 1/(1-μ)` and
`(A Z_(j+1)(u))² ≥ (1-μ)C`: the predecessor has bounded
dimensionless amplitude even when its successor is very large.

On the right-selected branch there is a different verified first-hit
deadline. Given positive ahead-tail pressure bounded below and a
post-zero positive dose greater than two, a sufficiently remote
successor's actual unit negative-exposure first hit must precede the
end of the positive lobe window. This need not place the hit before
the central zero.

For `q³=μ` and each fixed regularizer `ε>0`, the upstream
logarithm also yields a nonnegative weighted space-time entropy.
Its squared amplitude-mismatch and sign-orientation residuals are
summable up to a finite endpoint. The right boundary term vanishes:
`q^j ∫₀ᵀ |Z_j| → 0`. The terminal pass uses separate continuity
of the scalar traces, summability of the weighted log potential,
and a monotone cutoff argument. It does not require a critical-norm
trace and does not bound the unweighted shell loads.

A separate no-go result excludes a nondecreasing scale-synchronous
profile rising from zero to one under
`f' (s) = q (f(s/q)² - f(qs) f(s))`. This rules out that
specific profile, not arbitrary local concentration or blowup.

The charged predecessor at such an exact maximum reaches zero
within `16(S-u)/(μ(1-μ)^2 C)` for sufficiently large `C`, while
the successor stays large throughout this short window. A separate
local entropy-burst lemma gives a logarithmic lower bound whenever
a hot successor persists and the still-small predecessor has a
linear upper envelope. The quantitative connection of that burst
to a contradiction for all critical initial data is not established.

At the exact remote cone maxima of a hypothetical nonextendible
solution, the **unweighted single-shell entropy** on an intrinsic
window of length `c(S-u)/sqrt(C)` is arbitrarily large. The
global entropy is weighted by `q^j`, so these facts do not
contradict one another. Independent period-two calculations verify
the bilateral model's exact energy flux, its adjacent tail ratio
at a zero, and a reciprocal bound for positive solutions; this
module does not assert full bilateral pulse existence in Lean.

The seed constraint can be kept as an exact history identity:
on a positive successor suffix, the derivative of its logarithm
equals twice the negative signed predecessor times the fraction
of suffix energy in the boundary shell. Accordingly, for a fixed
critical solution and sufficiently high shells, a normalized peak
of height `C` must pay at least
`M + (log C)/2 - log(S-u)` in this **effective** exposure after
any start in a fixed compact proper interval, for any prescribed
surcharge `M`. Mere predecessor amplitude does not count if
the successor carries little of its own suffix. The estimate
still gives no uniform upper bound on that history.

After the successor turns nonnegative, its deeper suffix can only
decrease. Effective exposure `D` in that phase puts an
`exp(-2D)` upper bound on the deeper fraction at the peak.
A peak with a substantial deeper fraction must therefore have
paid most of a large effective seed debt earlier, before that
nonnegative phase. This is a time/scale decomposition, not a
restriction that excludes both alternatives.

A fixed proper anchor now gives a no-gap condition on every high
**suffix** of a hypothetical nonextendible trajectory: the
late supremum of the unweighted normalized suffix tends to
infinity as its index tends to infinity. Once a late suffix
supremum were bounded at a sufficiently high shell, the small
initial normalized suffixes and Grönwall would propagate that
bound to all later indices. It follows that every sufficiently
high shell, not just a subsequence, must accumulate arbitrarily
large negative exposure after the anchor. The attenuated supremum
after discounting that exposure is summable from the fixed
critical seed. This does not say every high shell has a large
positive lobe or impose a uniform chronological spacing.

At a hot peak the **signed** negative net exposure on the older
shell already carries a seed lower bound before the left intrinsic
window. This is a distinct Duhamel estimate from the effective
delivery on the central shell. An ancestral shell that is
still nonpositive also bounds the physical reservoir available
before the peak: via its monotone suffix, an arbitrarily tiny
descendant seed cannot be multiplied to a fixed target without
a correspondingly large ancestral reservoir. The estimates
do not yet prevent such reservoirs or control spacing between
their successive peaks.

There is also a cofinal **terminal-age** threshold: in a
nonextendible trajectory every sufficiently high shell must
exceed `(T-t) (-Z_j(t))_+ > 1` after any prescribed proper
anchor. A unit bound at just one distant shell would make its
successor's normalized suffix nonincreasing, and the small anchor
seeds propagate the unit bound to the entire right tail.

For adjacent suffixes the exact signed exposure identity can
be summed without estimating each initial suffix separately.
The resulting Jensen estimate charges an additional logarithm
of the number of participating shells relative to the total
initial normalized suffix budget of the block, along with an
explicit geometric loss for moving to older suffixes. This is
a lower bound; a matching global upper bound is still open.

The unit threshold can be imposed on **effective** negative
delivery, retaining the exact energy fraction of the outgoing
boundary shell. The first effective unit hits are strictly
ordered at all sufficiently high shells and converge to the
terminal time. Through the successor's first hit, the next
terminal-age cone remains bounded by its small anchor seed.
Between neighboring hits, the effective signed integral after
subtracting the reciprocal-age baseline tends to infinity.
Physical conservation bounds the logarithmic clock by a linear
function of the shell index, so these ordered windows also
require arbitrarily large average effective excess per unit of
log time. The current estimates do not give an upper bound on
that average for arbitrary critical data.

Strong physical convergence further implies that the physical
geometric time scale at these hits is negligible compared with
the remaining lifetime: `(sqrt μ)^(N+i)/(T−α_i) → 0`.
Thus the affine upper bound for the logarithmic clock is not
asymptotically saturated with a bounded error.

The large average can be localized further to a band where the
receiving shell remains strictly negative, both its own and the next
normalized suffix energies are at most `η`, and the receiving shell
accounts for at least `1−η` of its normalized suffix energy, for any
`η>0`. This uses the last lower-level crossing before the first crossing
of a prescribed upper energy: the effective excess integral
`(log(c)-log(d))/2` is exact for the band from energy `d` to `c`. The affine upper clock guarantees cofinally bounded
log-time gaps; on some subintervals of those very gaps the integral
and its average can both be arbitrarily large. In particular, the
large average does not require either a large receiving amplitude
or a small receiving-shell energy fraction. A bound on its upstream
drive is still missing; this is a necessary condition, not a
general continuation theorem.

The cold band can be paired with an earlier **non-overlapping
upstream preheating band** for the same event. Use a first, low-energy
crossing to force a large driver at the middle shell. That driver
must itself have been built up across its upstream boundary, from a
small anchor seed. The later receiving-shell charge is taken after
that first low-energy crossing, so the upstream and downstream
charge intervals are disjoint and ordered. On both bands the receiver
accounts for at least `1−η` of its suffix energy; throughout the entire
two-band history the last receiving suffix is bounded by `η`.
The total excess charge and its logarithmic-time average on each
band can both exceed any given thresholds, on the very same event.
This pins down necessary chronological preheating, but does not
provide a uniform upper budget or establish global continuation.

Coldness and angular concentration **alone** cannot yield a
datum-independent upper bound. A translated and dilated explicit
two-shell solution is global, has a negative and arbitrarily cold
receiving shell on the fixed interval `[0,1]` with clock horizon
`T=2`, and has no deeper energy. The receiving shell accounts for
all of its suffix energy, yet effective excess over that fixed
interval can be arbitrarily large as the initial state varies.
This is an obstruction to a local estimate, not a singular solution,
and it does not rule out a bound using one fixed datum's ordered
preheating history or its conserved energy.

### Terminal backflow and sparse cold cuts

Reflecting time and reversing signs bounds an earlier normalized
suffix energy by its later energy times the exponential of twice
the intervening positive exposure at its left boundary. The
inequality survives the endpoint limit using the strong physical
trace. Hence arbitrarily distant cuts with bounded terminal suffix
energy times their positive-return amplification suffice for
continuation. In particular, it is enough that arbitrarily distant
terminal cuts have a nonpositive left boundary and a bounded
normalized suffix. Neither this condition nor the proof assumes
that the full terminal trace is bounded.

For a hypothetically nonextendible solution, the ordered effective
front gives a signed round trip at every indexed cut with a cold
terminal suffix, without imposing a terminal sign there. Its forward excess lies between two adjacent unit
hits. After the second hit, if the terminal normalized suffix is
less than `C`, the same boundary must return more effective log
charge than `-log(T−α_{i+1}) − log(C)/2`. The charges occur on
disjoint intervals, and the required return diverges if the terminal
values on these cuts stay bounded. This does not yet bound the
return budgets or force such cuts in arbitrary critical trajectories.

### Relative physical tail at the remaining-time scale

Let `r = sqrt μ` and let `B_(n+1)` be the physical suffix energy
strictly above interface `n`. At any moving cuts `n_i → ∞` and proper
times `u_i → T` with `T−u_i ≤ r^(n_i)`, the proper and terminal
suffix energies compare in **both** directions up to a factor
`1+ε`, for every fixed `ε>0` and all sufficiently large `i`.
Unlike strong physical convergence alone, this is a relative
comparison even for very small tail energies, and its formulation
also includes zero mass. It follows from both signs of suffix
Grönwall and the vanishing scaled boundary coordinate uniformly
on the remaining proper interval.

At an effective unit hit at shell `j>n`, the same estimate gives
a lower bound on terminal physical tail energy at any older cut
with `T−u ≤ r^n`. If the terminal physical tail decays at least
as `C r^(2βn)` with `0<β≤1`, a backward spatial bootstrap propagates
the terminal envelope up to cuts with `(T−u)M ≤ r^((1−β)n)`, for a
constant `M` depending only on the conserved norm and the envelope.
It improves the upper slope of the hit log clock from `−log r` to
`(1−β)(−log r)`. This is valid even for some traces not in the
critical space, but is not a general continuation proof.

The same backward induction can use the actual terminal spectrum
instead of an exponential envelope. Writing `B_k(T)` for terminal
physical suffix energy, every effective unit hit at `j` requires
some `k ≤ j` with `e (T−u) sqrt(B_k(T)) / r^k ≥ 1`. Thus the
geometric log-clock bound can use the running maximum of the
normalized terminal suffix amplitudes, not the conserved norm
inserted anew at every cut.

## 16. Integration of Mark's chain (2026-12-11)

On 2026-12-11 Mark chose to merge the chain into this branch. The chain is `research/R003-relative-terminal-tail-dot`, 35 commits from `a74469d` to `6af7139`, written by Mark with GPT. The merge commit is `81424bb`.

- **Text.** The chain's README sections, from "Stage 10 independent extension" to "Relative physical tail at the remaining-time scale", are unchanged. They follow §15 after a one-line provenance note.
- **Conflicts.** They came only from appended lists and text: the root imports, the required audit names and this README. Both sides were kept, and no Lean proof was edited.
- **Audit and cache.** Commit `57db3ba` adds eleven headline theorems of the chain to the required audit names. It also lists the eleven newer files that import Mathlib directly as cache sources.
- **Root-level scripts.** The chain also brought five audit scripts at the repository root (`AngularFrontAudit.lean`, `ColdCounterexampleAudit.lean`, `ColdPreheatAudit.lean`, `TerminalReturnAudit.lean`, `TerminalThermalAudit.lean`). They are kept as committed.

**Verification of the merged tree.** This was executed, not cited: a Linux cloud container with Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, Mathlib built from source.
- `lake --wfail build` passed (2685 jobs, no warnings).
- `scripts/AuditAxioms.lean` passed for 1753 theorem declarations, including 258 required, with only `propext`, `Classical.choice` and `Quot.sound`.
- The source scan passed.
- Log: `verification/2026-12-11-cloud-container-merge.log`. The review of the chain is in `reviews/2026-12-11-terminal-chain.md`.

**Combined picture.** Stage 11 and the chain use the same identity T_j' = −2Z_{j−1}Z_j² in opposite time directions. Forward from 0 it gives T_j(t) ≤ T_j(0) exp(2∫₀ᵗ (Z_{j−1})⁻) (`tail_growth`). Backward from a later time it gives the chain's return budgets, which are paid in (Z_{j−1})⁺.

The chain proves the following for 0 < μ < 1. A critical solution that cannot be continued past T has a terminal coordinate trace, and the trace loses no physical energy. The trace is unbounded above, and remote shells flip from negative to positive arbitrarily close to T. Conversely, an upper bound on the positive part of the trace gives continuation (`extend_of_bounded_positive_terminal_trace`).

**What is still missing.** For arbitrary critical data, a terminal trace that is unbounded above still has to be ruled out. Stage 11 gives a different sufficient condition, a bound on the negative exposures that is uniform in j, and that bound is not proved either. As of this section, the Kiselev–Zlatoš question remained open; §17 records the later result.

## 17. Global well-posedness for all critical data (OpenAI Codex, model 6.3 Astra, added 2026-12-11)

On 2026-12-11 Jingci Ma ran OpenAI Codex (model 6.3 Astra) on top of the terminal-trace results. It produced 12 Lean files `Obukhov/Astra*.lean`, about 1,150 lines. They are added here unchanged, without changes to any existing Lean definition or proof. The other commits of the same day on that line of work (ChatGPT Dot; further continuation criteria for two-anchor, split-pair and negative-pair budgets) are not part of this release.

**Headline theorems.**
- `Obukhov.Astra.global_critical`: for 0 < μ < 1 and every Z0 ∈ ℓ² there is Z : ℝ → ℓ² with Z(0) = Z0 and Z'(t) = F_μ(Z(t)) (derivative in ℓ², within [0,∞)) for every t ≥ 0.
- `Obukhov.Astra.wellposed_critical`: the same, plus uniqueness among all such solutions.
- `Obukhov.Astra.KZ_critical`: for ρ = λ^α > 1 and every X0 ∈ H^α (Σ ρ^{2(k+1)} X0_k² < ∞) there is X with X(0) = X0 that is a Kiselev–Zlatoš solution (`KZSol`: X ∈ C([0,T]; H^α) and every coordinate equation holds) on every [0,T]; any other such global solution with the same datum equals X for t ≥ 0.
- `Obukhov.Astra.extend_critical` is the key step: every solution on a half-open interval [0,T) extends past T, with no sign or decay hypothesis.

**Statement check (Claude, 2026-12-11).** The Astra files use `L2`, `F`, `prev`, `Xrhs`, `Hnorm2`, `KZSol` and `IsPreterminalSolution` as defined in the files already in this repository, and they change no existing Lean definition or proof. The commit that adds them also adds one root import, 13 required audit names and two cache sources, and updates the documentation. The data hypothesis is only membership in H^α. The parameter range is all λ > 1 and α > 0. The solution notion is the strong one of §5, and uniqueness holds among all solutions of that kind. Sign convention and shell indexing are those of §1 and §5. A scan found no `sorry`, `admit`, `axiom`, `native_decide`, `extern`, `implemented_by` or custom elaborator; the only options set are two `maxHeartbeats` values. The proof of `KZ_critical` uses 403 project declarations in 50 files.

**Second check against the paper (2026-12-12).** Claude and ChatGPT (Dot) each compared `KZ_critical` again with Kiselev–Zlatoš (arXiv:math/0507129): their equation (1.3), u_j' = λ^j u_{j−1}u_j − λ^{j+1}u_{j+1}² for j ≥ 0 with u_{−1} = 0, is `Xrhs` under u_j = −X_j (Lean index j) with their λ equal to ρ = λ^α here. Their H^1 norm Σ λ^{2j}u_j² differs from the Lean weight Σ ρ^{2(k+1)}X_k² by the constant factor ρ², so the spaces agree. `KZSol` is the class C([0,T]; H^s) of their Proposition 2.1, and their open question is whether their Theorem 1.2 (global regularity for s > 1) holds for s = 1.

**Verification.** Executed in a Linux cloud container with Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` built from source, before the files were copied here (that run was on the development branch, and its log is not included here): `lake --wfail build` passed, and `scripts/AuditAxioms.lean` passed; `global_critical`, `wellposed_critical` and `KZ_critical` depend only on `propext`, `Classical.choice` and `Quot.sound`. In this repository, GitHub Actions on the commit that adds the files passed the source scan, `lake --wfail build` (2697 jobs) and the axiom audit for 1875 theorem declarations, 271 of them required by name.

**What is not done.** No mathematician has read the Astra argument. A step-by-step sketch written by Claude from the Lean source, with each step mapped to its Lean lemma, is in [`notes/AstraGlobalSketch.md`](notes/AstraGlobalSketch.md); it has not been checked by a person. It should be written up and checked against Kiselev–Zlatoš and Cheskidov–Dai–Palasek by experts before it is described as a solution of their question. Sections 0–16 are kept as written; where they say the question is open, they describe the state before this section.
