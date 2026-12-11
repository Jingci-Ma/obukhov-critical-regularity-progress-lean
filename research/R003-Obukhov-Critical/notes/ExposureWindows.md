# R003: exposure windows on a putative finite-time singular trajectory

**Formalization status.** The first hits, their order and convergence, the
weighted charge and the summed condition (including continuation under
non-summability) are checked in
[`ExposureSummability.lean`](../Obukhov/ExposureSummability.lean).
The sparse-dip example and permanently negative-tail estimate below are
paper arguments only.

## Setup and first hits

Fix \(0<\mu<1\). Consider a critical \(\ell^2\) solution of
\(Z_n'=\mu Z_{n+1}^2-Z_{n-1}Z_n\), with the missing left neighbor zero, on \([0,T)\), where \(0<T<\infty\) and the critical norm is unbounded before \(T\). Let
\[
x_n(t)=(-Z_n(t))_+,\quad a_n=x_n(0),\quad
A_n(t)=\int_0^t x_n(s)\,ds .
\]
All integrals below are proper; no value at \(T\) is assumed. Each \(A_n\) is continuous and nondecreasing on every proper compact time interval. The comparison from Module A is
\[
x_{n+1}(t)\le a_{n+1}e^{A_n(t)},\qquad A_{n+1}(t)\le T a_{n+1}e^{A_n(t)}.
\]
Since \(a_n\to0\), Module A's logarithmic lower bound ensures for every sufficiently large \(k\) both \(a_{k+1}>0\) and \(A_k(t)>1\) for some \(t<T\). Define \(\tau_k\) as the first time \(A_k=1\), well-defined by continuity and \(A_k(0)=0\). Enlarge the starting index \(K\) so \(eT a_{k+1}\le 1/2\) for all \(k\ge K\). Then
\[
A_{k+1}(\tau_k)\le eT a_{k+1}<1,
\]
so \(\tau_k<\tau_{k+1}\). Also \(\tau_k\uparrow T\): for each \(S<T\), the solution has bounded norm \(M_S\) on \([0,S]\), giving \(A_{k+1}(S)\le S a_{k+1}e^{S M_S}\to0\), hence \(\tau_k>S\) eventually.

## Window charge and summed obstruction

Set \(\delta_k=\tau_{k+1}-\tau_k>0\). Integrating the coordinate comparison only over this window and using monotonicity gives
\[
1-eT a_{k+1}\le 1-A_{k+1}(\tau_k)
\le \delta_k a_{k+1}e^{A_k(\tau_{k+1})}.
\]
Thus the logarithmic charge obeys
\[
\int_{\tau_k}^{\tau_{k+1}}x_k(s)\,ds = A_k(\tau_{k+1})-1
\ge \log\frac{1-eT a_{k+1}}{\delta_k a_{k+1}}-1.
\]
This saves a further \(\log(T/\delta_k)\) relative to using the horizon \(T\) in the denominator. The finite-window comparison does not require a sign flip or monotonicity of the actual coordinate; only the exposure is nondecreasing.

The geometric energy \(E=\sum_{n\ge0}\mu^n Z_n(t)^2\) is constant on each compact time interval by the existing weighted identity with weights \(\mu^n\); hence the same \(E\) works for all \(t<T\). Thus \(x_k\le\sqrt E\,\mu^{-k/2}\). For each finite \(m\ge K\), multiply the window inequality by \(\mu^{k/2}\) and sum:
\[
\sum_{k=K}^m \mu^{k/2}
\left[\log\frac{1}{\delta_k a_{k+1}}-\log 2-1\right]
\le \sqrt E\sum_{k=K}^m\delta_k\le\sqrt E(T-\tau_K).
\]
Because \(\delta_k\le T\), the same bound with \(T\) in the logarithm follows. The logarithms \(\log[1/(T a_{k+1})]\) are nonnegative on this tail, and \(\sum\mu^{k/2}\) converges. Consequently a necessary condition for finite-time unboundedness is
\[
\sum_{k\text{ sufficiently large}}\mu^{k/2}\log\frac{1}{T a_{k+1}}<\infty.
\]
For data whose weighted logarithms diverge, the norm cannot become unbounded at any finite horizon. Module A's continuation theorem rules out a finite endpoint of the maximal solution in this class; local existence is the usual cutoff ODE argument. This condition does not exclude, for example, ordinary power-law negative tails.

## Sparse dips that distinguish the summed and single-shell tests

Let \(\beta=-\tfrac12\log\mu>0\), choose \(r\in(1/2,1)\), and choose increasingly separated spike sites \(n_j\ge1\), \(j=1,2,\dots\). Put
\[
\ell_n=2\log(n+2),\qquad H_j=e^{\beta(n_j-1)}/j,\qquad
L_n=\max\left(\ell_n,\max_{j:n_j\le n} r^{n-n_j}H_j\right),\qquad Z_n(0)=-e^{-L_n}.
\]
An empty inner maximum is omitted. The \(n_j\) can be chosen inductively so there is an increasingly large gap between spikes and an intermediate baseline site \(m_j\in(n_j,n_{j+1})\) with \(L_{m_j}=\ell_{m_j}\): finitely many earlier exponential recoveries eventually fall below the increasing baseline. The data are strictly negative and square-summable (\(e^{-L_n}\le(n+2)^{-2}\)), while the baseline sites prevent membership in an exponentially stronger weighted \(\ell^2\) class. Also \(L_{n+1}\ge r L_n\), so
\[
\frac{a_n}{a_{n+1}^2}=e^{2L_{n+1}-L_n}\ge e^{(2r-1)L_n}\to\infty.
\]
The cubic ratio diverges as well. Neither the simple cubic-valley nor the previously proposed quadratic-valley hypothesis applies.

At each \(n_j\), \(e^{-\beta(n_j-1)}L_{n_j}\ge1/j\), so the weighted sum of logarithms diverges. Yet
\[
e^{-\beta(n-1)}L_n\to0.
\]
Indeed the scaled baseline tends to zero; each fixed scaled recovery decays geometrically by the factor \(r e^{-\beta}<1\); and for \(j\ge J\), every scaled recovery is at most \(1/J\). Thus the crude single-shell test that compares the weighted logarithm at a late site with the fixed coefficient \(T\sqrt E\) from physical energy never applies sufficiently far out. The summed test still applies. This distinguishes from that *crude* single-shell test, not from every possible trajectory-dependent exposure estimate.

## A second obstruction if the tail stays strictly negative

Suppose in addition that \(Z_j(t)<0\) on the entire preterminal interval for all sufficiently large \(j\), so \(x_j=-Z_j\) there. Writing \(B(s)=A_{k-1}(s)-A_{k-1}(\tau_k)\), one has the exact identity
\[
(x_k e^{-B})'=-\mu x_{k+1}^2e^{-B}
\quad\text{on }[\tau_k,\tau_{k+1}].
\]
Positivity therefore bounds the weighted square integral by \(x_k(\tau_k)/\mu\). Weighted Cauchy–Schwarz and monotonicity of \(B\) imply
\[
x_k(\tau_k)\,\delta_k\,
\exp\!\left(A_{k-1}(\tau_{k+1})-A_{k-1}(\tau_k)\right)
\ge\mu(1-eT a_{k+1})^2.
\]
This demands an already large old tip or additional exposure in the older shell over the same window. Using the integrating factor from time zero instead gives
\[
A_{k-1}(\tau_{k+1})\ge
\log\frac{\mu(1-eT a_{k+1})^2}{a_k\delta_k}.
\]
There is no proved estimate here forcing these windows to have nonsummable lengths for all permanently negative tails. This is the remaining obstruction, not a regularity proof for the endpoint.

