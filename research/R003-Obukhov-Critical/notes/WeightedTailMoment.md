# R003: Sign-independent weighted tail moment and a stronger blow-up obstruction

**Formalization status.** The sign-independent subendpoint spacetime bound,
weighted log-summability, and continuation if that series diverges are verified
in `WeightedMoment.lean`, `WeightedExposureBridge.lean`, and
`WeightedRegularity.lean`. The Lean bridge uses `x ≤ 1+x²` and telescopes the
disjoint intervals, rather than retaining the paper's sharper squared-window
charge. The endpoint discrete gradient estimate and the resulting
weighted-log criterion are now verified in `WeightedMomentEndpoint.lean` and
`EndpointRegularity.lean`. The sharpness and separating examples below remain
paper arguments.

**Full geometric endpoint.** With q³ = μ, on the first-hit window
I_k = [τ_k,τ_(k+1)], the 1-Lipschitz negative part gives
q^k x_k ≤ |v_(k+1)−v_k| + q^(k+1) x_(k+1).
The successor's exposure integrated over I_k is at most one. Since
|d| ≤ 1+d², this bounds the weighted predecessor charge by the window
length, its integral of the endpoint gradient budget, and the summable
term q^(k+1). Thus the full endpoint weight q^k, without the pointwise
denominator, is verified in `WeightedEndpointWindow.lean` and
`EndpointRegularity.lean`. The earlier pointwise-weight derivation below
remains a valid weaker estimate.

## Setup

Let \(0<\mu<1\), \(0<T<\infty\), and let \(Z:[0,T)\to\ell^2(\mathbb N_0;\mathbb R)\) be an Obukhov solution,
\[
  Z_k'=\mu Z_{k+1}^2-Z_{k-1}Z_k,\qquad Z_{-1}=0.
\]
Integrals involving \(T\) and a nonnegative integrand mean increasing limits of proper integrals; no value of the solution at \(T\) is assumed. All differentiations take place on proper intervals \([0,S]\), \(S<T\).

The physical energy \(E=\sum_k\mu^k Z_k^2\) is constant. For completeness, \(\ell^2\)-continuity and the bounded diagonal operator with entries \(\mu^k\) give differentiability of this quadratic form, and \(\sum_{k\ge0}\mu^k Z_k Z_{k+1}^2\) converges absolutely by \(\|Z\|_\infty\|Z\|_2^2\). After shifting the index, the upper and lower transfer terms cancel in the derivative, including at the left boundary. In particular \(|Z_0|^2\le E\). The existing sign-Lyapunov site bound gives a simpler formalization option: \((\sqrt\mu)^k |Z_k(t)|\le\|Z(0)\|_2\) on all proper intervals.

## Signed linear moment

For \(0<r<\mu^{2/3}\), define
\[
 B_r(Z)=-\sum_{k\ge0}r^k Z_k,\quad P_r(Z)=\sum_{k\ge0} r^k Z_k^2,\quad v_k=r^{k/2}Z_k .
\]
The functional \(B_r:\ell^2\to\mathbb R\) is bounded linear, e.g. \(|B_r(Z)|\le \|Z\|_2\sum_k r^k\), so its time derivative is \(B_r(Z')\) by the chain rule. Also \(r^2/\mu<1\) (because \(r<\mu^{2/3}<\sqrt{\mu}\)); weighted Cauchy–Schwarz yields the stronger bound along solutions
\[
 |B_r(Z(t))|\le \sqrt{\frac E{1-r^2/\mu}}.
\]
Alternatively, summing the geometric per-site bound above gives \(|B_r(Z(t))|\le \|Z(0)\|_2/(1-r/\sqrt{\mu})\). No differentiation of an unbounded linear functional or interchange of an improper time integral is needed.

Absolute convergence of the products follows either from \(Z\in\ell^2\) or \(v\in\ell^2\). Direct index shifts give the exact identity
\[
 \frac{d}{dt} B_r(Z(t))=\sqrt{r}\sum_{k\ge0}v_kv_{k+1}-\frac{\mu}{r}(P_r-Z_0^2).
\]
Since \(\sum v_kv_{k+1}\le P_r\), with \(d_r=\mu/r-\sqrt r>0\) this implies
\[
 d_r\int_0^S P_r(Z(t))\,dt
 \le 2\sqrt{\frac{E}{1-r^2/\mu}}+\frac{\mu}{r}ES,\qquad 0\le S<T.
\]
Letting \(S\uparrow T\) gives finite weighted spacetime dissipation with a bound depending on only \(\mu,r,E,T\). The argument does not impose any sign, monotonicity, or flip hypothesis.

## Connection to the checked first-hit window lemmas

Suppose the critical norm is unbounded before \(T\). Use the Lean results in ExposureSummability and ExposureWindows to obtain a tail of times \(\tau_k<\tau_{k+1}<T\) with \(A_k(\tau_k)=1\), where \(A_k(t)=\int_0^t(-Z_k(s))_+\,ds\), and \(\tau_k\uparrow T\). Set \(a_{k+1}=(-Z_{k+1}(0))_+>0\) and \(\delta_k=\tau_{k+1}-\tau_k\). By enlarging the start index \(K\), assume \(e T a_{k+1}\le1/2\) and \(\log(1/(T a_{k+1}))\ge0\) for \(k\ge K\). With
\[
  c_k=\int_{\tau_k}^{\tau_{k+1}}(-Z_k(s))_+\,ds,\qquad
  L_k=\log\!\frac1{T a_{k+1}},
\]
the verified single-window lower bound gives \(L_k\le c_k+1+\log 2\), since \(\delta_k\le T\). In fact \(c_k\ge \log((1-eT a_{k+1})/(\delta_k a_{k+1}))-1\). Since the windows are disjoint, two applications of Cauchy–Schwarz on finite ranges yield
\[
 \sum_{k=K}^m r^{k/2} c_k
 \le \sqrt{\sum_{k=K}^m\delta_k}\sqrt{\sum_{k=K}^m\int_{\tau_k}^{\tau_{k+1}}r^k Z_k(s)^2\,ds}
 \le \sqrt T\left(\int_0^T P_r\,dt\right)^{1/2}.
\]
Consequently a necessary condition for finite-time unboundedness is
\[
       \sum_{k\text{ sufficiently large}}r^{k/2}\log\!\frac1{T a_{k+1}}<\infty
       \quad\text{for every }0<r<\mu^{2/3}.
\]
More precisely, with \(D_k=[\log((1-eT a_{k+1})/(\delta_k a_{k+1}))-1]_+\), the same proof gives \(\sum_{k\ge K}r^k D_k^2/\delta_k\le\int_0^T P_r\,dt\). Conversely, divergence of any one proposed weighted log series forces a bounded critical norm and hence continuation past \(T\) by ExposureContinuation. The new condition still does not rule out ordinary algebraic tails. Algebraic \(a_k\) gives \(L_k=O(\log k)\); many shrinking window schedules, such as \(\delta_k\propto q^k\) for \(r<q<1\), are compatible with all the scalar bounds just derived.

## Explicit strict separation

Fix \(\mu<r<\mu^{2/3}\), and \(1/2<\theta<1\). Choose \(n_j\ge j\), \(j\ge1\), increasing rapidly, and set
\[
 \ell_n=2\log(n+2),\quad H_j=r^{-(n_j-1)/2}/j,\quad
 L_n^*=\max\left(\ell_n,\max_{j:n_j\le n}\theta^{n-n_j}H_j\right),
 \quad Z_n(0)=-e^{-L_n^*}.
\]
Choose \(n_{j+1}\) after some intermediate baseline index \(m_j>n_j\) at which all finitely many previous decaying spikes lie below \(\ell_{m_j}\). The data are strictly negative and in critical \(\ell^2\) by the polynomial baseline upper bound on their magnitudes. At the baseline indices \(m_j\) they are exactly \((m_j+2)^{-2}\) in magnitude, precluding every exponentially stronger weighted \(\ell^2\) norm. Since \(L^*_{n+1}\ge\theta L_n^*\), both the quadratic and cubic valley ratios diverge (e.g. \(a_n/a_{n+1}^2\ge e^{(2\theta-1)L_n^*}\to\infty\)).

The old series with weight \(\mu^{k/2}\) converges: the baseline log is summable, and the total contribution of the \(j\)-th decaying spike, measured in the \(k=n-1\) index, is at most
\[
 \frac{(\mu/r)^{(n_j-1)/2}}{j(1-\sqrt\mu\,\theta)},
\]
which is summable in \(j\). The new \(r^{k/2}\) series diverges, since at \(n=n_j\) its contribution is at least \(1/j\). Replacing \(\log(1/a_{k+1})\) by \(\log(1/(T a_{k+1}))\) only subtracts a summable constant term. Thus the necessary condition genuinely strengthens the preceding test, and excludes finite-time unboundedness for these data without relying on a sign flip or higher regularity.

## Endpoint and limits

At \(\rho=\mu^{2/3}\), the same bounded moment satisfies the exact weaker dissipation identity
\[
 B_\rho'=\frac{\sqrt\rho}{2}\left(Z_0^2-\sum_{k\ge0}(v_{k+1}-v_k)^2\right)
\]
by expanding the squares. The time integral of the gradient sum is finite. The discrete Cauchy–Schwarz estimate
\[
  v_k^2/(k+1)\le Z_0^2+\sum_{j\ge0}(v_{j+1}-v_j)^2
\]
and disjoint window integration yield the necessary endpoint series with weights \(\rho^{k/2}/\sqrt{k+1}\). At \(r>\mu^{2/3}\), any long finite block of unit \(v_k\) supported away from 0 makes \(B_r'=\sqrt r(L-1)-(\mu/r)L>0\) for sufficiently large block length \(L\), so this particular uniform dissipative estimate cannot pass the threshold. At the threshold the same blocks rule out an unweighted Poincaré inequality bounding \(\sum v_k^2\) by their squared discrete gradient.

A constant-magnitude negative Besov tail is outside critical \(\ell^2\), so first-hit machinery forcing \(a_k\to0\) does not apply to that tail. The spacetime estimate by itself is not a bound on the critical norm, and does not conflict with long-run amplification or known rough-class blow-up. This note makes no general endpoint or novelty claim.


## Strict separation of the endpoint test (paper)

Let q³ = μ and use the sparse-spike construction above with heights
H_j = sqrt(n_j) q^(-(n_j-1))/j. Keep the same polynomial baseline and
geometric recoveries with θ between 1/2 and 1. At the spike n_j, the
endpoint weight at k=n_j-1 is q^(n_j-1)/sqrt(n_j), so the contribution
is at least 1/j. All strictly smaller geometric weights q' < q have
convergent weighted-log series: the total contribution of the j-th spike
is bounded by sqrt(n_j)(q'/q)^(n_j-1)/(j(1-q'θ)). The polynomial baseline
and the valley-exclusion comparison are as above. This separates the
endpoint test from the collection of all subendpoint tests; it is not a
regularity proof for ordinary algebraic tails.
