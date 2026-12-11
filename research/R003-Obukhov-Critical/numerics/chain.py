"""Stage 11 numerics: long chains of tip phases, and the tail bound of Obukhov/Tail.lean.

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1} = 0), mu = 1/4, K = 40 sites.
Data: a unit tip followed by an infinite-looking run of fuel -f_k (sites s+1 .. K-1), with
  geometric fuel  f_k = 1e-2 rho^i     (rho = 0.5, 0.7, 0.85; these data lie in H^s for some s > alpha)
  power fuel      f_k = 1e-2 (i+1)^-p  (p = 0.6, 1.0; in H^alpha but in no H^s with s > alpha)
where i = k - s - 1 counts fuel sites, and two starts:
  D: tip -1 at site s = 4, nothing behind it;  A: older wake 30 at site 0, tip -1 at site s = 2.
Each run stops when site K-6 flips.

Part 1 (phases).  Tip phase of site k from the flip of k-1 to the flip of k, notation of
sharp.py: E = Z_{k-3}, D = Z_{k-2}, P = Z_{k-1}, v = -Z_k (V = v(b)), w = -Z_{k+1}, R^2 = P^2 + mu v^2.
  S/B    shielded (sign hypotheses and rbar < 1, as in sharp.py) or not
  q/V, rbar, D(b)/R0 as in sharp.py;  zmax = max of D/R over the phase;  Rc/R0 = R(c)/R(b)
  sqmuX  = sqrt(mu) int v;  L = int sqrt(mu) v D P/R^2 (angle loss);  G = int mu sqrt(mu) P w^2/R^2 (gain)
         (exactly sqrt(mu) X = pi/2 + L - G, since the angle arctan(P/(sqrt(mu) v)) runs from 0 to pi/2)
  V/f    tip at the start of the phase over the initial value |Z_k(0)| of the same site
  dur*V  duration of the phase times V
Part 2 (tail).  For each site j that flips at t_j, after the flips of j-1 and j-2:
  C_j  = int_0^{t_j} (Z_j)^-  (negative exposure), split into the time before the flip of j-2
         ("fuel"), the phase of tip j-1 ("ignition", site j is w there) and its own tip phase ("tip")
  Lean bound (site_exposure_bound, j+1):  Z_{j+1}(t)^2 <= T_{j+1}(Z(0)) exp(2 int_0^t (Z_j)^-),
  T_{j+1}(z) = sum_{k > j} mu^{k-j-1} z_k^2.  Checked on a grid of [0, t_j] for the full tail
  (tail_growth): ratio = max over the grid of T_{j+1}(Z(t)) / (T_{j+1}(Z(0)) exp(2 int_0^t (Z_j)^-)),
  which is 1 at t = 0.  At t_j it bounds the new tip V_{j+1} = |Z_{j+1}(t_j)|; bound/V is its ratio to V.
For longer chains with power-law fuel see critical.py.
Usage: python3 chain.py
"""
import numpy as np
from scipy.integrate import solve_ivp
from blocking import rhs, flips, site, nodes, MU, flip_event
from sharp import phase

mu = MU
sq = np.sqrt(mu)
K = 40
CASES = [('D', 'geo', 0.5), ('D', 'geo', 0.7), ('D', 'geo', 0.85), ('D', 'pow', 0.6), ('D', 'pow', 1.0),
         ('A', 'geo', 0.7), ('A', 'pow', 1.0)]


def datum(start, kind, par, f0=1e-2):
    Z0 = np.zeros(K)
    if start == 'D':
        s = 4
    else:
        s = 2
        Z0[0] = 30.0
    Z0[s] = -1.0
    i = np.arange(K - s - 1)
    Z0[s+1:] = -(f0*par**i if kind == 'geo' else f0*(i + 1.0)**(-par))
    return Z0


def solve(Z0):
    return solve_ivp(rhs, [0, 1e12], Z0, args=(mu,), method='LSODA', rtol=1e-10, atol=1e-30,
                     dense_output=True, events=[flip_event(K - 6)])


def tailE(Z, j):
    w = np.array([mu**(k - j) if k >= j else 0.0 for k in range(Z.shape[0])])
    return np.tensordot(w, Z**2, axes=(0, 0))


def phase_rows(sol, Z0):
    fl = flips(sol, Z0)
    rows = []
    for k in sorted(fl):
        if k < 2 or k + 1 >= K or (k - 1) not in fl or not fl[k-1] < fl[k]:
            continue
        b, c = fl[k-1], fl[k]
        p = phase(sol, mu, k, b, c)
        gn, gw = nodes(sol, b, c)
        Z = sol.sol(gn)
        D, P, v, w = site(Z, k-2), Z[k-1], -Z[k], -Z[k+1]
        R2 = P**2 + mu*v**2
        p['L'] = np.sum(gw*sq*v*D*P/R2)
        p['G'] = np.sum(gw*mu*sq*P*w**2/R2)
        tt = np.linspace(b, c, 4001)
        Zt = sol.sol(tt)
        Rt = np.sqrt(Zt[k-1]**2 + mu*Zt[k]**2)
        p['zmax'] = np.max(site(Zt, k-2)/Rt)
        p['Rc'] = Rt[-1]/(sq*p['V'])
        p['Vf'] = p['V']/(-Z0[k])
        p['durV'] = (c - b)*p['V']
        rows.append(p)
    return rows


def tail_rows(sol, Z0):
    fl = flips(sol, Z0)
    rows = []
    for j in sorted(fl):
        if j + 1 >= K or (j - 1) not in fl or (j - 2) not in fl:
            continue
        tj = fl[j]
        parts = []
        for a, b in ((0.0, fl[j-2]), (fl[j-2], fl[j-1]), (fl[j-1], tj)):
            gn, gw = nodes(sol, a, b)
            parts.append(np.sum(gw*np.maximum(-sol.sol(gn)[j], 0)))
        C = sum(parts)
        T0 = tailE(Z0[:, None], j + 1)[0]
        V = abs(sol.sol(tj)[j+1])
        tt = np.unique(np.concatenate([sol.t[sol.t <= tj], np.linspace(0, tj, 2000)]))
        Zt = sol.sol(tt)
        neg = np.maximum(-Zt[j], 0)
        cum = np.concatenate([[0.0], np.cumsum(0.5*(neg[1:] + neg[:-1])*np.diff(tt))])
        ratio = np.max(tailE(Zt, j + 1)/(T0*np.exp(2*cum)))
        rows.append(dict(j=j, C=C, parts=parts, VT=V/np.sqrt(T0), eC=np.exp(C),
                         bV=np.sqrt(T0)*np.exp(C)/V, ratio=ratio))
    return rows


def show(i, n):
    return i < 6 or i % 5 == 0 or i == n - 1


def derived(p):
    return dict(qV=p['q']/p['V'], DbR=p['Db']/(sq*p['V']), zmax=p['zmax'], Rc=p['Rc'], sqX=sq*p['X'],
                L=p['L'], G=p['G'], eX=np.exp(p['X']), Vf=p['Vf'], durV=p['durV'])


def rng(vals):
    return f"{min(vals):.3g}-{max(vals):.3g}"


if __name__ == "__main__":
    print("Stage 11: long chains (mu = 1/4, K = 40).  Part 1: tip phases.  Part 2: negative exposure and the tail bound.")
    allph, alltail, summ = [], [], []
    for start, kind, par in CASES:
        Z0 = datum(start, kind, par)
        sol = solve(Z0)
        ph = phase_rows(sol, Z0)
        tl = tail_rows(sol, Z0)
        allph += ph
        alltail += tl
        name = f"{start}, {'geometric rho' if kind == 'geo' else 'power p'} = {par}"
        short = f"{start} {kind} {par}"
        print(f"\n== {name}: {len(ph)} tip phases, t_end = {sol.t[-1]:.3g}")
        print("   k S/B   q/V    rbar  D(b)/R0  zmax  Rc/R0  sqmuX     L      G     e^X     V/f   dur*V")
        for i, p in enumerate(ph):
            if show(i, len(ph)):
                d = derived(p)
                rb = f"{p['rb']:6.3g}" if np.isfinite(p['rb']) else "   inf"
                print(f"  {p['k']:3d}  {'S' if p['shielded'] else 'B'} {d['qV']:7.3g} {rb} {d['DbR']:7.3g}"
                      f" {d['zmax']:6.3g} {d['Rc']:6.3g} {d['sqX']:6.3g} {d['L']:6.3g} {d['G']:6.3g}"
                      f" {d['eX']:7.3g} {d['Vf']:7.3g} {d['durV']:6.3g}")
        print("  pattern (S shielded, B not):", "".join('S' if p['shielded'] else 'B' for p in ph))
        print("  tail:  j     C_j   fuel    ign    tip | V_{j+1}/sqrt(T_{j+1}(0))   e^C_j  bound/V  ratio-1")
        for i, r in enumerate(tl):
            if show(i, len(tl)):
                print(f"       {r['j']:3d} {r['C']:7.3f} {r['parts'][0]:6.3f} {r['parts'][1]:6.3f} {r['parts'][2]:6.3f} |"
                      f" {r['VT']:12.4g} {r['eC']:15.4g} {r['bV']:8.3g} {r['ratio'] - 1:9.1e}")
        if kind == 'pow':
            js = np.array([r['j'] for r in tl[-15:]])
            fu = np.array([r['parts'][0] for r in tl[-15:]])
            print(f"  fuel part of C_j over the last 15 sites: slope {np.polyfit(js, fu, 1)[0]:.4f} per site")
        last = [derived(p) for p in ph[-10:]]
        row = {key: rng([d[key] for d in last]) for key in last[0]}
        row['S'] = f"{sum(p['shielded'] for p in ph[-10:])} of 10"
        row['C'] = rng([r['C'] for r in tl[-10:]])
        for n in range(3):
            row[('fuel', 'ign', 'tip')[n]] = rng([r['parts'][n] for r in tl[-10:]])
        row['bV'] = rng([r['bV'] for r in tl[-10:]])
        row['shk'] = ",".join(str(p['k']) for p in ph if p['shielded']) or "none"
        summ.append((short, row))

    print("\nSettled ranges (min-max over the last 10 tip phases of each run; C_j, its parts and bound/V over the last 10 sites):")
    print("  quantity " + "".join(f"{s:>15s}" for s, _ in summ))
    for key, lab in (('S', 'shielded'), ('qV', 'q/V'), ('DbR', 'D(b)/R0'), ('zmax', 'zmax'), ('Rc', 'Rc/R0'),
                     ('sqX', 'sqmuX'), ('L', 'L'), ('G', 'G'), ('eX', 'e^X'), ('Vf', 'V/f'), ('durV', 'dur*V'),
                     ('C', 'C_j'), ('fuel', ' fuel'), ('ign', ' ign'), ('tip', ' tip'), ('bV', 'bound/V')):
        print(f"  {lab:8s} " + "".join(f"{r[key]:>15s}" for _, r in summ))
    print(f"\nAll runs: {len(allph)} tip phases, {sum(p['shielded'] for p in allph)} shielded.  Shielded sites k by run: "
          + "; ".join(f"{s}: {r['shk']}" for s, r in summ))
    print(f"Tail bound (tail_growth) on the grids: largest ratio - 1 = {max(r['ratio'] for r in alltail) - 1:.1e} over"
          f" {len(alltail)} sites (the ratio is 1 at t = 0; the bound needs ratio <= 1 up to rounding)")
    print(f"bound/V at the flips: {min(r['bV'] for r in alltail):.3f} to {max(r['bV'] for r in alltail):.3f}")
    print(f"angle identity check: max |sqrt(mu) X - (pi/2 + L - G)| = "
          f"{max(abs(sq*p['X'] - (np.pi/2 + p['L'] - p['G'])) for p in allph):.2e}")
