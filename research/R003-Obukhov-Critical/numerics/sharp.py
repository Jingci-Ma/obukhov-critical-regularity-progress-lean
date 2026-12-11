"""Stage 10 numerics: shielded steps (Obukhov/Sharp.lean).

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1} = 0), mu = 1/4, the runs of collapse.py.
A tip phase of site k runs from b = flip of k-1 to c = flip of k.  Lean indexing m = k-2:
  E = Z_{k-3} (site behind the older wake), D = Z_{k-2} (older wake), P = Z_{k-1} (wake),
  v = -Z_k (tip, V = v(b)), w = -Z_{k+1} (ignition site, fuel w0 = w(b)), R0 = sqrt(mu) V.
With the observed shield q = min of E over [b,c]:
  Dm   = D(b) + mu^2 V^2/q                              (shield_cap, Stage 9)
  rbar = mu sqrt(mu) V/(q - Dm)                          (least r with mu sqrt(mu) V + r Dm <= r q)
  lin  = max over [b,c] of (D - D(b) e^{-q(t-b)} - rbar P)/R0         (shield_linear: <= 0)
  X    = int_b^c v,  Xbar = (pi/2 + D(b)/(2q))/((1 - rbar) sqrt(mu))  (shielded_exposure: X <= Xbar)
  w(c) <= w0 e^{Xbar}                                                  (shielded_ignition)
A phase is "shielded" when it has the sign hypotheses and rbar < 1.
mu = 1/4 instance (shielded_ignition_quarter): E >= 3V/4 on [b,c] and D(b) <= V/32 give
  w(c) <= exp(5 pi/4 + 5/96) w0 ~ 53.5 w0.
Pairs (shielded_then_any): phase 1 = tip k on [a,b], then [b,c] up to the flip of k+1, with
  u1 = -Z_{k+1}(a), w0' = -Z_{k+2}(b), new = -Z_{k+2}(c), v1 = -Z_k(a):
  new <= e^{Xbar_1}/sqrt(mu) u1 + w0'; quarter instance new <= 2 exp(5 pi/4 + 5/96) u1 + w0' ~ 107 u1 + w0'.
The pairs are those of shield.py (Stage 9), so the coverage of both stages can be compared.
Usage: python3 sharp.py
"""
import numpy as np
from blocking import simulate, flips, site, nodes, MU
from collapse import runs
from shield import pairs as stage9_pairs, DELTA, C1, C2

G4 = np.exp(5*np.pi/4 + 5/96)      # factor of shielded_ignition_quarter


def phase(sol, mu, k, b, c):
    """Quantities of the tip phase of site k on [b, c] (b need not be a flip; signs checks P(b) = 0)."""
    sq = np.sqrt(mu)
    ts = sol.t
    tt = np.unique(np.concatenate([[b, c], ts[(ts > b) & (ts < c)], np.linspace(b, c, 3000)]))
    Z, Zb, Zc = sol.sol(tt), sol.sol(b), sol.sol(c)
    scale = max(1.0, np.max(np.abs(Z)))
    tol = 1e-12*scale
    E, D, P, tip = site(Z, k-3), site(Z, k-2), Z[k-1], Z[k]
    V, w0, wc = -Zb[k], -Zb[k+1], -Zc[k+1]
    Db = Zb[k-2] if k >= 2 else 0.0
    signs = bool(np.all(D >= -tol) and np.all(P >= -tol) and np.all(tip[:-1] < tol)
                 and abs(Zb[k-1]) <= 1e-9*scale and V > 0)
    q = float(np.min(E))
    gn, gw = nodes(sol, b, c)
    X = float(np.sum(gw*(-sol.sol(gn)[k])))
    Dm = Db + mu**2*V**2/q if q > 0 else np.inf
    rb = mu*sq*V/(q - Dm) if q > Dm else np.inf
    lin = float(np.max(D - Db*np.exp(-q*(tt - b)) - rb*P))/(sq*V) if rb < np.inf else np.nan
    Xb = (np.pi/2 + Db/(2*q))/((1 - rb)*sq) if rb < 1 else np.inf
    shielded = signs and rb < 1
    quarter = signs and q >= 0.75*V and 0 <= Db <= V/32
    return dict(k=k, b=b, c=c, V=V, w0=w0, wc=wc, Db=Db, q=q, rb=rb, lin=lin, X=X, Xb=Xb,
                signs=signs, shielded=shielded, quarter=quarter)


def tip_phases(sol, mu, Z0):
    """Tip phases of sites k >= 2 that start at the flip of k-1 and end at the flip of k."""
    flip = flips(sol, Z0)
    K = len(Z0)
    out = []
    for k in sorted(flip):
        if k < 2 or k + 1 >= K or (k - 1) not in flip:
            continue
        b, c = flip[k-1], flip[k]
        if b < c:
            out.append(phase(sol, mu, k, b, c))
    return out


def pair_rows(sol, mu, Z0):
    """The consecutive pairs of shield.py, with the Stage 10 quantities of their first phase."""
    flip = flips(sol, Z0)
    K = len(Z0)
    old = stage9_pairs(sol, mu, Z0)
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
        p1 = phase(sol, mu, k, a, b)
        ts = sol.t
        t2 = np.unique(np.concatenate([[b, c], ts[(ts > b) & (ts < c)], np.linspace(b, c, 3000)]))
        Z2, Za, Zb, Zc = sol.sol(t2), sol.sol(a), sol.sol(b), sol.sol(c)
        tol = 1e-12*max(1.0, np.max(np.abs(Z2)))
        s2 = bool(np.all(Z2[k] >= -tol) and np.all(Z2[k+2] <= tol) and Za[k+1] <= tol and Zb[k+1] <= tol)
        v1, u1, w0p, new = -Za[k], -Za[k+1], -Zb[k+2], -Zc[k+2]
        gen = p1['shielded'] and s2
        qua = p1['quarter'] and s2
        bgen = np.exp(p1['Xb'])/np.sqrt(mu)*u1 + w0p if gen else np.nan
        bqua = 2*G4*u1 + w0p if qua else np.nan
        out.append(dict(k=k, v1=v1, u1=u1, w0p=w0p, new=new, p1=p1, s2=s2, gen=gen, qua=qua,
                        bgen=bgen, bqua=bqua))
    assert [p['k'] for p in out] == [p['k'] for p in old]
    for p, o in zip(out, old):
        use2 = o['s_two'] and o['cap2'] <= DELTA
        use1 = o['s_first'] and o['cap1'] <= DELTA
        b2 = 0.8*o['v1'] + 0.4*o['u1'] + C2*o['w0']
        b1 = 0.8*o['v1'] + C1*o['u1'] + o['w0']
        p['s9'] = use1 or use2
        p['b9'] = min([x for x, u in ((b2, use2), (b1, use1)) if u], default=np.nan)
    return out


def fmt(x, f):
    return format(x, f) if np.isfinite(x) else "-"


if __name__ == "__main__":
    mu = MU
    allph, allpr, multiph, multipr = [], [], [], []
    print("Stage 10: shielded tip phases (mu = 1/4).  Columns: tip site k; sg = sign hypotheses;")
    print("q/V = min E/V; D(b)/R0; rbar; lin = max (D - D(b)e^{-q(t-b)} - rbar P)/R0 (must be <= 0);")
    print("e^X observed and e^Xbar (shielded_exposure); w(c)/w0; Q = mu = 1/4 instance applies; S/B = shielded or not.")
    for label, Z0, T in runs(mu):
        sol = simulate(Z0, mu, T)
        ph = tip_phases(sol, mu, Z0)
        pr = pair_rows(sol, mu, Z0)
        allph += ph
        allpr += pr
        if label.startswith("R"):
            continue
        multiph += ph
        multipr += pr
        print(f"\n== {label}")
        print("   k sg    q/V   D(b)/R0    rbar        lin    e^X   e^Xbar    w(c)/w0  Q  S/B")
        for p in ph:
            gain = p['wc']/p['w0'] if p['w0'] > 0 else np.nan
            print(f"  {p['k']:3d}  {int(p['signs'])} {p['q']/p['V']:7.3g} {p['Db']/(np.sqrt(mu)*p['V']):9.3g}"
                  f" {fmt(p['rb'], '7.3g'):>7s} {fmt(p['lin'], '10.2e'):>10s} {np.exp(p['X']):6.3g}"
                  f" {fmt(np.exp(p['Xb']), '8.3g'):>8s} {fmt(gain, '10.3g'):>10s}  {int(p['quarter'])}"
                  f"  {'S' if p['shielded'] else 'B'}")
        print("  pattern (tip phases in order, S = shielded):",
              "".join('S' if p['shielded'] else 'B' for p in ph))
        print("  pairs:   k   q1/v1  D(a)/v1   u1/v1   w0'/v1   new/v1   new/u1  gen/new  qua/new"
              "  st9/new  covered")
        for p in pr:
            p1 = p['p1']
            cov = "+".join(n for n, u in (("10q", p['qua']), ("10", p['gen']), ("9", p['s9'])) if u) or "-"
            print(f"         {p['k']:3d} {p1['q']/p['v1']:7.3g} {p1['Db']/p['v1']:8.3g} {p['u1']/p['v1']:7.3g}"
                  f" {p['w0p']/p['v1']:8.2e} {p['new']/p['v1']:8.3g} {p['new']/p['u1']:8.3g}"
                  f" {fmt(p['bgen']/p['new'], '8.3g'):>8s} {fmt(p['bqua']/p['new'], '8.3g'):>8s}"
                  f" {fmt(p['b9']/p['new'], '8.3g'):>8s}  {cov}")

    def summary(name, ph, pr):
        sh = [p for p in ph if p['shielded']]
        qu = [p for p in ph if p['quarter']]
        print(f"\n{name}: {len(ph)} tip phases, {sum(p['signs'] for p in ph)} with the sign hypotheses,"
              f" {len(sh)} shielded (rbar < 1), {len(qu)} satisfy the mu = 1/4 instance.")
        if sh:
            print(f"  shield_linear: largest lin over shielded phases = {max(p['lin'] for p in sh):.3g}"
                  f" (R0 units); phases with lin > 1e-9: {sum(p['lin'] > 1e-9 for p in sh)}")
            print(f"  shielded_exposure: X <= Xbar in {sum(p['X'] <= p['Xb'] for p in sh)} of {len(sh)};"
                  f" e^Xbar/e^X from {min(np.exp(p['Xb'] - p['X']) for p in sh):.3g}"
                  f" to {max(np.exp(p['Xb'] - p['X']) for p in sh):.3g}; rbar from"
                  f" {min(p['rb'] for p in sh):.3g} to {max(p['rb'] for p in sh):.3g}")
            for nm, grp in (("rbar <= 0.25", [p for p in sh if p['rb'] <= 0.25]),
                            ("rbar > 0.25", [p for p in sh if p['rb'] > 0.25])):
                if grp:
                    print(f"    {len(grp)} phases with {nm}: e^Xbar/e^X from"
                          f" {min(np.exp(p['Xb'] - p['X']) for p in grp):.3g} to"
                          f" {max(np.exp(p['Xb'] - p['X']) for p in grp):.3g}")
            ig = [p for p in sh if p['w0'] >= 0]
            print(f"  shielded_ignition: w(c) <= w0 e^Xbar in {sum(p['wc'] <= p['w0']*np.exp(p['Xb']) for p in ig)}"
                  f" of {len(ig)} (w0 >= 0)")
        if qu:
            iq = [p for p in qu if p['w0'] >= 0]
            print(f"  shielded_ignition_quarter: w(c) <= 53.5 w0 in {sum(p['wc'] <= G4*p['w0'] for p in iq)}"
                  f" of {len(iq)}; observed w(c)/w0 from {min(p['wc']/p['w0'] for p in iq):.3g}"
                  f" to {max(p['wc']/p['w0'] for p in iq):.3g}")
        gen = [p for p in pr if p['gen']]
        qua = [p for p in pr if p['qua']]
        s9 = [p for p in pr if p['s9']]
        print(f"  pairs: {len(pr)}; shielded_then_any (observed q): {len(gen)}; quarter instance: {len(qua)};"
              f" Stage 9 instances: {len(s9)}; Stage 9 or quarter: {sum(p['s9'] or p['qua'] for p in pr)}")
        bad = [p for p in gen if p['new'] > p['bgen']] + [p for p in qua if p['new'] > p['bqua']]
        print(f"  violations of the pair bounds: {len(bad)}")
        if qua:
            print(f"  quarter bound/new from {min(p['bqua']/p['new'] for p in qua):.3g} to"
                  f" {max(p['bqua']/p['new'] for p in qua):.3g}; quarter bound/v1 from"
                  f" {min(p['bqua']/p['v1'] for p in qua):.3g} to {max(p['bqua']/p['v1'] for p in qua):.3g}")
        if qua:
            below = [p for p in qua if p['bqua'] < p['v1']]
            above = [p for p in qua if p['bqua'] >= p['v1']]
            print(f"  quarter bound < v1 in {len(below)} of {len(qua)} pairs (u1/v1 from"
                  f" {min(p['u1']/p['v1'] for p in below):.3g} to {max(p['u1']/p['v1'] for p in below):.3g})", end="")
            if above:
                print(f"; in the other {len(above)}: bound/v1 from {min(p['bqua']/p['v1'] for p in above):.3g}"
                      f" to {max(p['bqua']/p['v1'] for p in above):.3g}, u1/v1 from"
                      f" {min(p['u1']/p['v1'] for p in above):.3g} to {max(p['u1']/p['v1'] for p in above):.3g},"
                      f" observed new/v1 from {min(p['new']/p['v1'] for p in above):.3g}"
                      f" to {max(p['new']/p['v1'] for p in above):.3g}")
                print(f"    in those {len(above)}: first-phase factor V/u1 from"
                      f" {min(p['p1']['wc']/p['u1'] for p in above):.3g} to {max(p['p1']['wc']/p['u1'] for p in above):.3g}"
                      f" (bound 53.5); second step new/V from {min(p['new']/p['p1']['wc'] for p in above):.3g}"
                      f" to {max(p['new']/p['p1']['wc'] for p in above):.3g} (energy bound 1/sqrt(mu) = 2, plus w0'/V)")
            else:
                print()
        both = [p for p in qua if p['s9']]
        if both:
            print(f"  pairs covered by both stages: {len(both)}; Stage 9 bound/new from"
                  f" {min(p['b9']/p['new'] for p in both):.3g} to {max(p['b9']/p['new'] for p in both):.3g}")
            print(f"  Stage 9 bound / quarter bound from"
                  f" {min(p['b9']/p['bqua'] for p in both):.3g} to {max(p['b9']/p['bqua'] for p in both):.3g}")

    summary("Multi-step runs A-D", multiph, multipr)
    summary("All runs (A-D and 12 random runs)", allph, allpr)
