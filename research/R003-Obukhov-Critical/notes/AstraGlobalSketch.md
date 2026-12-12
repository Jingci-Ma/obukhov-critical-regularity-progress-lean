# R003: a readable sketch of the Astra proof of global well-posedness

**Status.** This note was written by Claude on 2026-12-12 by reading the Lean files
`Obukhov/Astra*.lean` (written by OpenAI Codex (6.3 Astra)) and the earlier results they cite. It
explains the argument step by step and gives the Lean declaration for each step. Lean checks the
declarations, not this note. The note itself has not been checked by a mathematician, and neither
has the argument. It may simplify or misdescribe a step; the Lean source is authoritative.

## The statement

Fix \(0<\mu<1\). Consider \(Z_n'=\mu Z_{n+1}^2-Z_{n-1}Z_n\) on \(\ell^2\), with the missing left
neighbour equal to zero.

- `Obukhov.Astra.global_critical`: every \(Z(0)\in\ell^2\) has a solution on \([0,\infty)\),
  differentiable in \(\ell^2\).
- `Obukhov.Astra.wellposed_critical`: it is unique.
- `Obukhov.Astra.KZ_critical`: the same in the original variables, for every \(\lambda>1\),
  \(\alpha>0\) and every datum in \(H^\alpha\), for the Kiselev–Zlatoš notion of solution
  (\(X\in C([0,T];H^\alpha)\) on every \([0,T]\), each coordinate equation satisfied).

The last two follow from the first with results that were already in the repository:
uniqueness (`unique`, `global_unique`) and the equivalence of solution notions (`kz_iff`).

## Step 0: reduction to one continuation theorem

`patch` (AstraPatch.lean) shows that local existence, uniqueness and the following statement give a
global solution:

> **Continuation** (`extend_critical`, AstraGlobal.lean). If \(Z\) solves the equation on a
> half-open interval \([0,T)\) with \(0<T<\infty\), then \(Z\) agrees on \([0,T)\) with a solution
> on some \([0,U]\), \(U>T\).

Local existence is `valley_local_solution`. The patching takes the supremum of the times up to
which a solution exists; if it were finite, continuation would push it further. So everything
rests on `extend_critical`, which is proved by contradiction. From now on, \(Z\) is a solution on
\([0,T)\) that cannot be continued past \(T\).

## Notation used by the Astra files

The files work with the sign-flipped, index-shifted coordinates
\[
x_k(t)=-Z_{k+2}(t)\qquad(\texttt{X Z k t},\ \text{Lean's numbering of }Z),
\]
so that \(x_k>0\) means a negative coordinate of \(Z\). Dropping the first two shells makes every
\(x_k\) have two genuine predecessors. In these variables (`X_der`)
\[
x_{k+1}'=x_k\,x_{k+1}-\mu\,x_{k+2}^2 .
\]
Three elementary consequences are used throughout (`X_amp`, `backward_pos`, `forward_nonpos`,
from the earlier `ahead_le`):

1. \(x_{k+1}(b)\le x_{k+1}(a)\exp\int_a^b x_k\) for \(a\le b<T\).
2. If \(x_k(b)>0\) then \(x_k(a)>0\) for every earlier \(a\): positivity cannot be created.
3. Hence if \(x_k(a)\le0\) then \(x_k\le0\) afterwards: a coordinate of \(Z\) that has become
   nonnegative stays nonnegative ("a flip is permanent").

The weighted suffix energy is
\[
E_k(t)=\sum_{n\ge0}\mu^n x_{k+n}(t)^2\qquad(\texttt{E}\ \text{in AstraGlobal.lean, i.e. }\texttt{frozenTailEnergy}\ \mu\ (k+2)).
\]
The structure `SuffixLaw` (AstraDichotomy.lean) collects what the argument needs about \(E\):

- **peel**: \(E_k=x_k^2+\mu E_{k+1}\);
- **derivative**: \(E_{k+1}'=2x_k\,x_{k+1}^2\), so \(E_{k+1}\) increases only while \(x_k>0\);
- **cold bound**: if \(0<x_j\le1\) for all \(j\ge k\) at time \(t\), then \(E_k(t)\le(1-\mu)^{-1}\);
- **vanishing**: \(\mu^{k+2}E_k(t)\to0\) as \(k\to\infty\), uniformly in \(t\in[0,T)\).

`actual_suffix` proves these for the actual solution. The vanishing property is the only input
that looks at the terminal time. It comes from the earlier terminal-trace result
`exists_strong_physical_terminal_trace`: the physically rescaled curve
\(t\mapsto(\mu^{n/2}Z_n(t))_n\) has a limit in \(\ell^2\) as \(t\to T\) (`physical_closure`), so its
tails are uniformly small on \([0,T]\), and \(\mu^{k+2}E_k\) is such a tail (`scaled_tail_eq`).

## Step 1: facts about a nonextendible solution

- **Compact tails** (`actual_compact`, `CompactTail`). On each \([0,a]\), \(a<T\), the solution is a
  continuous curve in \(\ell^2\), so \(x_j\to0\) uniformly on \([0,a]\).
- **Every far shell gets large** (`high_shells`). For every \(A>0\), every sufficiently far shell
  \(j\) has \(x_j(t)>A\) for some \(t<T\). Otherwise infinitely many shells satisfy \(x_j\le A\) on
  \([0,T)\), their negative exposures \(\int_0^t x_j\) are bounded by \(TA\), and the earlier
  exposure continuation theorem `extend_of_cofinal_exposure` continues the solution.
- **Records** (`actual_records`, `make_records`, `Records`). For every \(L\) and \(A\) there is a
  shell \(j\ge L\) and a time \(r<T\) with \(x_j(r)>A\) and \(x_i(t)\le x_j(r)\) for all shells
  \(i\) and all \(t\le r\): a new running maximum over all shells and all earlier times. The first
  shells are bounded by the earlier physical bound `preterminal_negPart_physical`, far shells are
  small on \([0,r]\) by compact tails, and a maximum over the finitely many remaining shells is
  attained.

## Step 2: windows (AstraSchedule.lean, AstraHits.lean)

Set
\[
B=\exp\!\Big(\frac{\pi}{2\sqrt\mu}+1\Big),\qquad
C^2=\mu\Big(B^2+\frac{\mu}{1-\mu}\Big)+\frac{\mu}{1-\mu},\qquad
K=\max\Big(TB,\ \frac{\pi}{2\sqrt\mu}+TC\Big)
\]
(`no_cascade`). `make_windows` builds, for all \(j\ge N\), times \(h_j<s_j<h_{j+1}<T\) with:

- \(h_j\) is the first time \(x_j\) reaches \(1\), and \(s_j\) the first time it reaches \(B\)
  (`Hit`, `first`);
- all \(h_j\) lie in a final interval of length less than \(1/C\) (`Windows.near`);
- the hits are ordered, \(h_j<h_{j+1}\) (`ordered`): if \(x_{j+1}\) reached \(1\) first, then
  \(\int_0^{h} x_j\le T\) and comparison 1 would give \(1\le x_{j+1}(0)e^{T}\), false because far
  shells start tiny;
- the **dose** \(\int_{h_j}^{h_{j+1}}x_j>K\) (`long_dose`, same reason with \(T+K\));
- since \(K\ge TB\), \(x_j\) must exceed \(B\) inside \([h_j,h_{j+1}]\), which gives \(s_j\)
  (`high_hit`).

Before \(h_j\), all shells \(k\ge j\) satisfy \(0<x_k\le1\) (`Windows.cold`), so the cold bound
applies there. At \(s_{j+1}\) the predecessor is positive (`Windows.pred`, from the left
derivative at a first hit, `Hit.predecessor`).

## Step 3: the angle bound (AstraAngle.lean)

This is the analytic core. Let \(F,G>0\) with \(\mu F<G\), and set
\[
\theta(t)=\arctan\frac{\sqrt\mu\,\sqrt{F(t)}}{\sqrt{G(t)-\mu F(t)}}\in\Big[0,\frac\pi2\Big)
\qquad(\texttt{phase}).
\]
In the applications \(F=E_{j+2}\), \(G\) is \(E_{j+1}\) or a constant, and with \(G=E_{j+1}\) the
denominator is \(|x_{j+1}|\) by the peel identity. `phase_derivative` computes \(\theta'\), and
`phase_rate` shows that, under the sign and size conditions listed in `phase_exposure`,
\[
\theta'/\sqrt\mu\ \ge\ u-C\qquad\text{where } u=x_{j+2},\ \ F\le u^2+C^2 .
\]
Integrating (`phase_exposure`):
\[
\int_a^b x_{j+2}\,dt\ \le\ \frac{\pi}{2\sqrt\mu}+(b-a)\,C .
\]
So on a window where the energy ratio stays in this regime, the exposure of shell \(j+2\) is
bounded by an absolute constant, whatever the size of \(x_{j+2}\).

## Step 4: no sign change at the windows (AstraDichotomy.lean)

**`sign_step`.** If \(x_j(h_{j+3})\le0\), then \(x_{j+1}(s_{j+3})\le0\).
Suppose not. On \([a,b]=[h_{j+3},s_{j+3}]\) the shells \(j+1,j+2\) are positive, \(E_{j+1}\) does
not increase (its derivative is \(2x_jx_{j+1}^2\) and \(x_j\le0\) stays so), \(x_{j+3}\le B\)
before its first hit of \(B\), and the tail from shell \(j+4\) on is cold. With the peel identity
this gives \(E_{j+2}\le x_{j+2}^2+\mu(B^2+\mu/(1-\mu))\le x_{j+2}^2+C^2\). The angle bound gives
\(\int_a^bx_{j+2}\le\pi/(2\sqrt\mu)+(b-a)C<\pi/(2\sqrt\mu)+1\), because the window is near \(T\).
But \(x_{j+3}\) rises from \(1\) to \(B\) on \([a,b]\), so comparison 1 forces
\(\int_a^bx_{j+2}\ge\log B=\pi/(2\sqrt\mu)+1\). Contradiction.

**`propagate`.** \(x_j(h_{j+3})>0\) for every \(j\ge N\). If one failed, `sign_step` and the
permanence of flips would give \(x_k(h_{k+3})\le0\) for all \(k\ge j\), hence
\(x_k(s_{k+2})\le0\) for all large \(k\): every far shell would have flipped before the next
shell reaches \(B\). Step 5 shows this is impossible.

## Step 5: ordered flips exclude records (AstraOrdered.lean, AstraRecord.lean)

**`no_ordered_records`.** Records and "\(x_k(s_{k+2})\le0\) for all \(k\ge L\)" cannot both hold.
Take a record at shell \(k+4\), time \(r\), value \(M\) larger than \(2B\) and \(2Be^{D}\), where
\(D\) is a constant depending only on \(\mu\).

- **Older cap** (`older_cap`, with `block_derivative`, `block_cap`). On \([p,r]\) with
  \(p=s_{k+2}\), the four-shell energy \(x_{k+1}^2+\mu x_{k+2}^2+\mu^2x_{k+3}^2+\mu^3x_{k+4}^2\) has
  derivative \(2x_k\,x_{k+1}^2-2\mu^4x_{k+4}\,x_{k+5}^2\). Both terms are \(\le0\) because of two
  sign conditions at the two ends of the block: the left shell has flipped, \(x_k\le0\) from \(p\) on
  (`forward_nonpos`), and the right shell is positive, \(x_{k+4}>0\), which holds at the record time
  \(r\) and therefore on all of \([p,r]\) by `backward_pos`. So the block energy is nonincreasing.
  At \(p\) it is at most \(4M^2\), since \(0\le x_{k+1},x_{k+2},x_{k+3},x_{k+4}\le M\) there, and
  hence \(-x_{k+1},-x_{k+2}\le (2/\sqrt\mu)M\) on \([p,r]\).
- **Large driver** (`pair_derivative`, `large_driver`). From \(l=s_{k+4}\) (where \(x_{k+4}=B\))
  until the first time \(q\) at which \(x_{k+4}=M/2\), the pair energy \(x_{k+3}^2+\mu x_{k+4}^2\)
  is nonincreasing (its derivative is \(2x_{k+2}x_{k+3}^2-2\mu^2x_{k+4}x_{k+5}^2\), with
  \(x_{k+2}\le0\) after its flip and \(x_{k+4}>0\) as above), so \(x_{k+3}\ge cM\) with
  \(c=\sqrt{3\mu}/2\).
- **Short hot time** (`hot_duration`). Differentiating \(w-(A/c)a\) with \(w=-x_{k+2}\),
  \(a=x_{k+3}\) gives a derivative at least \(\mu c^2M^2\), so \(M(q-l)\le D\).
- Since \(x_{k+3}\le M\) up to the record, \(\int_l^qx_{k+3}\le M(q-l)\le D\), and comparison 1
  gives \(M/2=x_{k+4}(q)\le Be^{D}\). This contradicts the choice of \(M\).

## Step 6: energy transfer and the final contradiction (AstraTransfer.lean)

**`transfer_step`.** If \(x_i(h_{i+3})>0\) for all \(i\ge N\), then
\[
E_{j+1}(h_{j+2})\ \le\ \mu\,E_{j+2}(h_{j+3})\qquad(j\ge N).
\]
Otherwise apply the angle bound on \([h_{j+2},h_{j+3}]\) with the constant
\(G=E_{j+1}(h_{j+2})\): it gives \(\int x_{j+2}\le\pi/(2\sqrt\mu)+TC\le K\), against the dose
\(\int_{h_{j+2}}^{h_{j+3}}x_{j+2}>K\) of Step 2.

**`no_cascade`.** With \(P_j=\mu^{j+3}E_{j+1}(h_{j+2})\), the transfer step says \(P_j\le P_{j+1}\)
for \(j\ge N\), and \(P_N>0\). But the vanishing property says \(\mu^{k+2}E_k\to0\) uniformly on
\([0,T)\), so \(P_j\to0\). Contradiction.

**`extend_critical`** assembles Steps 1–6: a nonextendible solution would have compact tails, a
suffix law, records and large far shells, and `no_cascade` rules that out.

## Map of the Lean files

| File | Role |
| --- | --- |
| `AstraHits.lean` | coordinates \(x_k\), comparison lemmas, first hits, ordering, dose |
| `AstraAngle.lean` | the phase \(\theta\) and the exposure bound `phase_exposure` |
| `AstraRecord.lean` | block and pair energies, `hot_duration` |
| `AstraSchedule.lean` | the windows \(h_j,s_j\) (`make_windows`) |
| `AstraMax.lean` | compact tails, records, `older_cap` |
| `AstraOrdered.lean` | `no_ordered_records` |
| `AstraDichotomy.lean` | `SuffixLaw`, `sign_step`, `propagate` |
| `AstraTransfer.lean` | `transfer_step`, `no_cascade` |
| `AstraPatch.lean` | `Extends`, `patch` |
| `AstraPhysical.lean` | `high_shells`, `actual_records`, cold bound, `physical_closure` |
| `AstraGlobal.lean` | `actual_suffix`, `extend_critical`, `global_critical`, `wellposed_critical` |
| `AstraKZ.lean` | `KZ_critical` |

## Earlier results the proof uses

`unique`, `global_unique`, `kz_iff` (Stage 1); `ahead_le` (Exposure.lean);
`valley_local_solution` (Valley.lean); `extend_of_cofinal_exposure` (ExposureContinuation.lean);
`preterminal_negPart_physical` (ExposurePhysical.lean); `frozenTailEnergy` and its peel and
derivative identities (FrozenAhead.lean, ExactConeMaxima.lean, NormalizedTailMaxima.lean);
`proper_uniform_square_tail` (ExactConeMaxima.lean); and
`exists_strong_physical_terminal_trace` (NoDefectTraceContinuation.lean), the terminal-trace input
behind the vanishing property.

## What a reader should check

The Lean proof leaves no gap, but a human reader should still confirm that the definitions mean
what the statements claim (project README §5 and §17), and should look at the three places where
the argument is least standard: the angle bound of Step 3, the use of the terminal physical trace
for the vanishing property, and the constants \(B,C,K,D\), which depend only on \(\mu\) and \(T\).
