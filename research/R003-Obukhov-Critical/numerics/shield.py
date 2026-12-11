"""Stage 9 numerics: consecutive tip phases, capped older wakes and shielding.

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1}=0), mu = 1/4.
A pair of consecutive tip phases: phase 1 on [a,b] has tip Z_k (wake Z_{k-1}, older wake Z_{k-2},
ignition Z_{k+1}) and ends at b, the flip of Z_k.  Phase 2 on [b,c] has tip Z_{k+1}, wake Z_k,
older wake Z_{k-1} (the wake left by phase 1) and, behind it, Z_{k-2} (the older wake of phase 1).
Lean indexing (Obukhov/Shield.lean): m = k-2.
  v1 = -Z_k(a), u1 = -Z_{k+1}(a), V = -Z_{k+1}(b), w0 = -Z_{k+2}(b);  R0(1) = sqrt(mu) v1,
  R0(2) = sqrt(mu) V.
  cap1 = max of Z_{k-2} over the part of [a,b] where -Z_k >= v1/5, divided by R0(1);
  cap2 = max of Z_{k-1} over the part of [b,c] where -Z_{k+1} >= V/5, divided by R0(2);
  q2   = min of Z_{k-2} over [b,c] (shielding of phase 2).
Lean instances (cap delta = 3/20, i.e. older wake <= 0.15 R0 while the tip is >= 1/5 of its start):
  capped_two_step_quarter  (cap2 <= 0.15):  -Z_{k+2}(c) <= 0.8 v1 + 0.4 u1 + 11 e^{16/3} w0
  capped_then_any_quarter  (cap1 <= 0.15, phase 1 from a flip):
                                            -Z_{k+2}(c) <= 0.8 v1 + 22 e^{16/3} u1 + w0
  shielded_two_step (a priori cap for phase 2): Z_{k-1}(b) + mu^2 V^2/q2 <= 0.15 R0(2).
Usage: python3 shield.py
"""
import numpy as np
from blocking import simulate, flips, site, MU
from collapse import runs

DELTA, KAPPA = 0.15, 0.2
C2 = 11*np.exp(16/3)     # fuel constant of capped_two_step_quarter
C1 = 22*np.exp(16/3)     # constant of u1 in capped_then_any_quarter

def pairs(sol, mu, Z0):
    K = len(Z0); sq = np.sqrt(mu)
    flip = flips(sol, Z0)
    out = []
    for k in sorted(flip):
        if k < 2 or k + 2 >= K or (k + 1) not in flip:
            continue
        if k - 1 in flip:
            a = flip[k-1]
        elif Z0[k-1] >= 0:
            a = 0.0
        else:
            continue
        b, c = flip[k], flip[k+1]
        if not (a < b < c):
            continue
        ts = sol.t
        t1 = np.unique(np.concatenate([[a, b], ts[(ts > a) & (ts < b)], np.linspace(a, b, 400)]))
        t2 = np.unique(np.concatenate([[b, c], ts[(ts > b) & (ts < c)], np.linspace(b, c, 400)]))
        Z1, Z2 = sol.sol(t1), sol.sol(t2)
        Za, Zb, Zc = sol.sol(a), sol.sol(b), sol.sol(c)
        scale = max(1.0, np.max(np.abs(Z1)), np.max(np.abs(Z2)))
        tol = 1e-12*scale
        v1, u1, V, w0 = -Za[k], -Za[k+1], -Zb[k+1], -Zb[k+2]
        R01, R02 = sq*v1, sq*V
        O1, O2 = site(Z1, k-2), site(Z2, k-2)        # older wake of phase 1 = site behind in phase 2
        tip1, tip2 = -Z1[k], -Z2[k+1]
        reg1, reg2 = tip1 >= KAPPA*v1, tip2 >= KAPPA*V
        cap1 = np.max(O1[reg1])/R01 if v1 > 0 else np.inf
        cap2 = np.max(Z2[k-1][reg2])/R02 if V > 0 else np.inf
        q2 = np.min(O2)
        P0a = Za[k-1]
        # sign hypotheses
        s_two = (np.all(Z1[k-1] >= -tol) and np.all(Z1[k+1] <= tol) and Za[k] <= tol and
                 np.all(Z2[k-1] >= -tol) and np.all(Z2[k] >= -tol) and
                 np.all(Z2[k+1][:-1] < tol) and np.all(Z2[k+2] <= tol))
        s_first = (np.all(O1 >= -tol) and np.all(Z1[k-1] >= -tol) and np.all(Z1[k][:-1] < tol)
                   and np.all(Z1[k+1] <= tol) and abs(P0a) <= tol and
                   np.all(Z2[k] >= -tol) and np.all(Z2[k+2] <= tol))
        new = -Zc[k+2]
        out.append(dict(k=k, v1=v1, u1=u1, V=V, w0=w0, new=new, cap1=cap1, cap2=cap2, q2=q2,
                        D0=Zb[k-1], s_two=s_two, s_first=s_first,
                        D01=(site(Za, k-2)/R01 if v1 > 0 else np.nan)))
    return out

if __name__ == "__main__":
    mu = MU; sq = np.sqrt(mu)
    allp, allm = [], []
    print("Consecutive tip phases (mu = 1/4).  cap1, cap2: largest older wake / R0 while the tip is >= 1/5 of its")
    print("start (phase 1, phase 2); D0/R0 of phase 1 at its start; shield: Z_{k-1}(b) + mu^2 V^2/q2 over R0(2);")
    print("new/v1: two-step ratio; bound/v1: the Lean bound of the applicable mu = 1/4 instance (- if none).")
    for label, Z0, T in runs(mu):
        sol = simulate(Z0, mu, T)
        ps = pairs(sol, mu, Z0)
        allp += ps
        if label.startswith("R"):
            continue
        allm += ps
        print(f"\n== {label}")
        print("   k  D0/R0(1)   cap1    cap2   shield     V/v1     w0/v1     new/v1   bound/v1  lemma")
        for p in ps:
            sh = (p['D0'] + mu**2*p['V']**2/p['q2'])/(sq*p['V']) if p['q2'] > 0 else np.inf
            b2 = (0.8*p['v1'] + 0.4*p['u1'] + C2*p['w0'])/p['v1']
            b1 = (0.8*p['v1'] + C1*p['u1'] + p['w0'])/p['v1']
            use2 = p['s_two'] and p['cap2'] <= DELTA
            use1 = p['s_first'] and p['cap1'] <= DELTA
            bd = min([x for x, u in ((b2, use2), (b1, use1)) if u], default=np.nan)
            lem = "+".join(n for n, u in (("first", use1), ("second", use2)) if u) or "-"
            print(f"  {p['k']:3d} {p['D01']:9.3g} {p['cap1']:7.3g} {p['cap2']:7.3g} {sh:8.3g} {p['V']/p['v1']:8.3g}"
                  f" {p['w0']/p['v1']:9.2e} {p['new']/p['v1']:10.3e} {bd:10.3e}  {lem}")
    n = len(allp)
    two = [p for p in allp if p['s_two'] and p['cap2'] <= DELTA]
    first = [p for p in allp if p['s_first'] and p['cap1'] <= DELTA]
    either = [p for p in allp if (p['s_two'] and p['cap2'] <= DELTA) or (p['s_first'] and p['cap1'] <= DELTA)]
    sh = [p for p in allp if p['s_two'] and p['q2'] > 0 and
          p['D0'] + mu**2*p['V']**2/p['q2'] <= DELTA*sq*p['V']]
    s8 = [p for p in allp if p['s_two'] and p['D0'] <= p['V']/200]
    print(f"\nAll runs (multi-step A-D and 12 random runs): {n} consecutive pairs.")
    print(f"  sign hypotheses of capped_two_step: {len([p for p in allp if p['s_two']])};"
          f" of capped_then_any: {len([p for p in allp if p['s_first']])}")
    print(f"  covered by capped_two_step_quarter (cap2 <= {DELTA}): {len(two)}")
    print(f"  covered by capped_then_any_quarter (cap1 <= {DELTA}): {len(first)}")
    print(f"  covered by at least one of them: {len(either)}")
    em = [p for p in either if any(p is q for q in allm)]
    sm = [p for p in allm if p['s_two'] or p['s_first']]
    sr = [p for p in allp if (p['s_two'] or p['s_first']) and not any(p is q for q in allm)]
    print(f"    multi-step runs A-D: {len(allm)} pairs, {len(sm)} with the sign hypotheses, {len(em)} covered")
    print(f"    random runs: {n - len(allm)} pairs, {len(sr)} with the sign hypotheses, {len(either) - len(em)} covered")
    print(f"  a priori by shielded_two_step at the same constants: {len(sh)}")
    print(f"  Stage 8 two_step_quarter (D0 <= V/200, for comparison): {len(s8)}")
    viol = []
    for p in two:
        if p['new'] > 0.8*p['v1'] + 0.4*p['u1'] + C2*p['w0']:
            viol.append(p)
    for p in first:
        if p['new'] > 0.8*p['v1'] + C1*p['u1'] + p['w0']:
            viol.append(p)
    print(f"  violations of the Lean bounds on covered pairs: {len(viol)}")
    caps = sorted([p['cap2'] for p in allp if p['s_two']] + [p['cap1'] for p in allp if p['s_first']])
    print(f"  caps observed (sorted, first 20): {' '.join(f'{x:.3g}' for x in caps[:20])}")
    unc = [p for p in allp if p not in either]
    print(f"  uncovered pairs: {len(unc)}; their min(cap1, cap2): "
          f"{' '.join(f'{min(p['cap1'], p['cap2']):.3g}' for p in unc)}")
