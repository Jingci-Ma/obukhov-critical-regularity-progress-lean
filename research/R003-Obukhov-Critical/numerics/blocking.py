"""Stage 7 numerics: can the older-wake factor be bounded?

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1}=0), mu = 1/4.
Tip phase of site k: Z_{k-1} >= 0 (wake P), Z_k < 0 (tip, v=|Z_k|), until Z_k flips.
Older wake D = Z_{k-2}; wake-tip radius R = sqrt(P^2 + mu v^2).

Quantities per tip phase (integrals are carried as ODE state variables):
  X     = int v                       (exposure; ignition factor of site k+1 is <= e^X)
  W     = int D^+                     (Stage 6 older-wake integral)
  We    = int (D - eps R)^+           (excess older wake, eps = 0.25, 0.5)
  Lss   = int D^+ sqrt(mu) v P / R^2  (the exact loss term of the tip angle)
Bounds compared (theta0 = arctan(P/(sqrt(mu) v)) at phase start):
  Stage 6:  sqrt(mu) X <= pi/2 - theta0 + W/2
  Stage 7:  (1-eps) sqrt(mu) X <= pi/2 - theta0 + We/2
  exact:    sqrt(mu) X <= pi/2 - theta0 + Lss
Backward-front bound for the older wake (Q = Z_{k-3} >= 0, D > 0, P = Z_{k-1}, R3 = Z_{k-4}):
  sqrt(mu) int D <= pi/2 - psi0 + (1/2) int R3^+ + (mu/2) int P^2/D,  psi0 = arctan(Q/(sqrt(mu) D)).

(The eps-variant and the backward-front bound are analytic remarks of Stage 7; the Lean files
contain tip_exposure (Stage 6), blocked_tip, step_cap, wake_le and older_exposure.)

Parts: 'block'  (blocked-tip examples: boundary site 0, interior site, interior with a comb),
       'lower'  (no-fuel blocked tip vs the Lean lower bound of blocked_tip),
       'multi'  (a front followed over many steps through constant fuel, four configurations),
       'fronts' (steady and big fronts: per-phase table and alternation statistics),
       'random' (random signed data, half with large positive spikes).
Usage: python3 blocking.py PART   (all parts are independent; each prints its own table)
"""
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

MU = 0.25
EPS = (0.25, 0.5)

def rhs(t, Z, mu):
    prv = np.concatenate([[0.0], Z[:-1]])
    return mu*np.append(Z[1:]**2, 0.0) - prv*Z

def simulate(Z0, mu, T, rtol=1e-10, atol=1e-13, events=None):
    """Plain lattice ODE with dense output; all integrals are computed afterwards."""
    return solve_ivp(rhs, [0, T], Z0, args=(mu,), method='LSODA', rtol=rtol, atol=atol,
                     dense_output=True, events=events)

GL_X, GL_W = np.polynomial.legendre.leggauss(8)

def nodes(sol, t0, t1):
    """Gauss-Legendre nodes/weights on [t0,t1], using the solver steps as breakpoints."""
    ts = sol.t
    brk = np.concatenate([[t0], ts[(ts > t0) & (ts < t1)], [t1]])
    a, b = brk[:-1, None], brk[1:, None]
    tt = ((a + b)/2 + (b - a)/2*GL_X[None, :]).ravel()
    ww = ((b - a)/2*GL_W[None, :]).ravel()
    return tt, ww

def site(Z, j):
    return Z[j] if 0 <= j < Z.shape[0] else np.zeros(Z.shape[1])

def flips(sol, Z0):
    """First time each initially negative site reaches 0 (root of the dense output)."""
    K = len(Z0); out = {}
    Y = sol.y
    for k in range(K):
        if Z0[k] < 0:
            idx = np.where(Y[k] >= 0)[0]
            if len(idx):
                j = idx[0]
                out[k] = brentq(lambda t: sol.sol(t)[k], sol.t[j-1], sol.t[j], xtol=1e-14, rtol=1e-13)
            elif sol.status == 1 and abs(Y[k, -1]) <= 1e-12*max(1.0, np.max(np.abs(Y[:, -1]))):
                out[k] = sol.t[-1]      # stopped by the flip event of this site
    return out

def phases(sol, mu, Z0):
    """Tip phases of sites k >= 2 that start at the flip of k-1 (or at 0) and end at the flip of k."""
    K = len(Z0); sq = np.sqrt(mu)
    flip = flips(sol, Z0)
    out = []
    for k in sorted(flip):
        if k < 2:
            continue
        if Z0[k-1] >= 0:
            t0 = 0.0
        elif k-1 in flip:
            t0 = flip[k-1]
        else:
            continue
        t1 = flip[k]
        if not t0 < t1:
            continue
        tt, ww = nodes(sol, t0, t1)
        Z = sol.sol(tt)
        scale = max(1.0, np.max(np.abs(Z)))
        if np.any(Z[k-1] < -1e-12*scale):
            continue
        Za, Zb = sol.sol(t0), sol.sol(t1)
        D = site(Z, k-2); P = np.maximum(site(Z, k-1), 0.0); v = np.maximum(-Z[k], 0.0)
        R = np.sqrt(P**2 + mu*v**2)
        R2 = np.where(R > 0, R**2, 1.0)
        v0 = -Za[k]; P0 = max(Za[k-1], 0.0); D0 = Za[k-2]
        th0 = np.arctan(P0/(sq*v0))
        r = dict(k=k, t0=t0, t1=t1, v0=v0, D0=D0, R0=np.sqrt(P0**2 + mu*v0**2))
        r['sX'] = sq*np.sum(ww*v)
        r['W'] = np.sum(ww*np.maximum(D, 0.0))
        r['We1'] = np.sum(ww*np.maximum(D - EPS[0]*R, 0.0))
        r['We2'] = np.sum(ww*np.maximum(D - EPS[1]*R, 0.0))
        r['L'] = np.sum(ww*np.maximum(D, 0.0)*sq*v*P/R2)
        r['b6'] = np.pi/2 - th0 + r['W']/2
        r['b7a'] = (np.pi/2 - th0 + r['We1']/2)/(1-EPS[0])
        r['b7b'] = (np.pi/2 - th0 + r['We2']/2)/(1-EPS[1])
        r['bex'] = np.pi/2 - th0 + r['L']
        if k+1 < K:
            u0 = -Za[k+1]; u1 = -Zb[k+1]
            r['ign'] = u1/u0 if u0 > 0 else np.nan
            r['cap'] = u1/np.sqrt(v0**2/mu + u0**2) if u0 > 0 else np.nan
        # backward-front bound for the older wake D = Z_{k-2} (needs Q = Z_{k-3} >= 0, D > 0)
        if k >= 3 and np.all(Z[k-3] >= -1e-12*scale) and np.all(D > 0) and D0 > 0:
            Q0 = Za[k-3]
            psi0 = np.arctan(Q0/(sq*D0))
            r['bw_lhs'] = sq*r['W']
            r['bw_R'] = np.sum(ww*np.maximum(site(Z, k-4), 0.0))/2
            r['bw_feed'] = mu/2*np.sum(ww*site(Z, k-1)**2/D)
            r['bw_rhs'] = np.pi/2 - psi0 + r['bw_R'] + r['bw_feed']
        out.append(r)
    return out

def show(name, ph, nshow=14):
    print(f"\n== {name}")
    print("   k      t0      v0     D0/R0 | sqrt(mu)X  St6-bnd  eps=.25  eps=.5   exact |     W   We(.25) We(.5)  loss | ign.fac  /cap")
    for r in ph[:nshow]:
        print(f"  {r['k']:3d} {r['t0']:8.3g} {r['v0']:8.2e} {r['D0']/r['R0']:8.3g} |"
              f" {r['sX']:8.4f} {r['b6']:8.4f} {r['b7a']:8.4f} {r['b7b']:8.4f} {r['bex']:7.4f} |"
              f" {r['W']:7.3f} {r['We1']:7.3f} {r['We2']:7.3f} {r['L']:6.3f} |"
              f" {r.get('ign', np.nan):8.3g} {r.get('cap', np.nan):6.3f}")

def show_bw(ph):
    rows = [r for r in ph if 'bw_lhs' in r]
    if rows:
        print("   backward-front bound for the older wake: k, sqrt(mu) int D, rhs = pi/2-psi0 + R-term + feed-term")
        for r in rows[:10]:
            print(f"     k={r['k']:3d} lhs={r['bw_lhs']:8.4f} rhs={r['bw_rhs']:9.4f} (R-term {r['bw_R']:.4f}, feed {r['bw_feed']:.4f})")

def alternation(ph):
    """Consecutive phases (k, k+1): returns list of (W_k, W_{k+1}, We_k, We_{k+1}) at eps=.25."""
    byk = {r['k']: r for r in ph}
    pairs = []
    for k in sorted(byk):
        if k+1 in byk and abs(byk[k+1]['t0'] - byk[k]['t1']) < 1e-9*max(1.0, byk[k]['t1']):
            a, b = byk[k], byk[k+1]
            pairs.append((a['W'], b['W'], a['We1'], b['We1'], a['D0']/a['R0'], b['D0']/b['R0']))
    return pairs

def summary(label, allph, allpairs):
    W = np.array([r['W'] for r in allph]); We = np.array([r['We1'] for r in allph])
    rat6 = max(r['sX']/r['b6'] for r in allph); rat7 = max(r['sX']/r['b7a'] for r in allph)
    print(f"\n-- {label}: {len(allph)} phases, {len(allpairs)} consecutive pairs")
    print(f"   max W = {W.max():.3f}, max We(.25) = {We.max():.3f};  max sqrt(mu)X/bound: Stage 6 {rat6:.3f}, eps=.25 {rat7:.3f}")
    if allpairs:
        P = np.array(allpairs)
        print(f"   max over pairs of min(W_n, W_n+1) = {np.min(P[:, :2], axis=1).max():.3f}"
              f"   (max W_n+W_n+1 = {np.sum(P[:, :2], axis=1).max():.3f})")
        print(f"   max over pairs of min(We_n, We_n+1) = {np.min(P[:, 2:4], axis=1).max():.3f}")
        nb = np.sum((P[:, 4] > 1) & (P[:, 5] > 1))
        print(f"   pairs with D0/R0 > 1 in both phases: {nb}")

def flip_event(j):
    def ev(t, y, mu):
        return y[j]
    ev.terminal = True; ev.direction = 1
    return ev

if __name__ == "__main__":
    mu = MU; sq = np.sqrt(mu)
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part in ("all", "block"):
        print("Blocked-tip examples: Z_s = D, Z_{s+1} = 0, Z_{s+2} = -1 (tip), fuel -f on s+3..s+10.")
        print("Only the first tip phase (site s+2) is analysed; it ends at the flip of Z_{s+2}.")
        print(" layout            D      f   | sqrt(mu)X  St6-bnd  eps=.25 bnd | W/2     We(.25)/2  loss | ign.factor  new tip/cap   t_flip")
        for layout in ("boundary s=0", "interior s=4", "comb s=6"):
            for D in (0.3, 3.0, 30.0, 300.0):
                for f in (1e-3, 1e-6):
                    s = {"boundary s=0": 0, "interior s=4": 4, "comb s=6": 6}[layout]
                    K = s + 14
                    Z0 = np.zeros(K); Z0[s] = D; Z0[s+2] = -1.0; Z0[s+3:s+11] = -f
                    if layout.startswith("comb"):
                        # older sites behind the older wake: D*G at s-2, D*G^2 at s-4, ... (zeros between)
                        G = 4.0*D/mu + 10.0
                        for i in range(1, s//2 + 1):
                            Z0[s-2*i] = D*G**i
                    Tmax = 2e5
                    sol = simulate(Z0, mu, Tmax, events=[flip_event(s+2)])
                    ph = [r for r in phases(sol, mu, Z0) if r['k'] == s+2]
                    if not ph:
                        tt, ww = nodes(sol, 0.0, sol.t[-1])
                        sx = sq*np.sum(ww*np.abs(sol.sol(tt)[s+2]))
                        print(f" {layout:14s} {D:7.1f} {f:6.0e} | no flip by t={sol.t[-1]:.0f} (status {sol.status});"
                              f" sqrt(mu)X so far {sx:.3f}, tip {sol.y[s+2, -1]:.2e}, ignition {sol.y[s+3, -1]:.2e}")
                        continue
                    r = ph[0]
                    print(f" {layout:14s} {D:7.1f} {f:6.0e} | {r['sX']:8.3f} {r['b6']:9.3f} {r['b7a']:9.3f}   |"
                          f" {r['W']/2:8.3f} {r['We1']/2:9.3f} {r['L']:7.3f} | {r['ign']:10.3e} {r['cap']:8.3f} {r['t1']:9.3g}")
    if part in ("all", "lower"):
        print("\nNo fuel, boundary site: Z_0 = D, Z_1 = 0, Z_2 = -v0 (Lean: blocked_tip).")
        print("   D/v0     T    sqrt(mu) int_0^T |Z_2|   Lean lower bound (D/(sqrt(mu) v0))(1-exp(-mu v0^2 T/D))   tip(T)")
        for D in (1.0, 10.0, 100.0):
            for T in (10.0, 100.0, 1000.0):
                Z0 = np.zeros(6); Z0[0] = D; Z0[2] = -1.0
                sol = simulate(Z0, mu, T)
                tt, ww = nodes(sol, 0.0, T)
                sx = sq*np.sum(ww*np.abs(sol.sol(tt)[2]))
                lb = D/sq*(1 - np.exp(-mu*T/D))
                print(f"  {D:6.1f} {T:6.0f}   {sx:12.4f}   {lb:12.4f}   {sol.y[2, -1]:10.3e}")
    if part in ("all", "fronts"):
        allph, allpairs = [], []
        K = 120; kk = np.arange(1, K+1).astype(float); Z0 = -kk**-0.6
        sol = simulate(Z0, mu, 14.0); ph = phases(sol, mu, Z0)
        show("steady front in fuel -k^-0.6 (K=120, T=14), phases 40-53", [r for r in ph if 40 <= r['k'] < 54])
        show_bw([r for r in ph if 40 <= r['k'] < 54])
        allph += ph; allpairs += alternation(ph)
        for f in (1e-2, 1e-3, 1e-4):
            m, K = 4, 40
            Z0 = np.zeros(K); Z0[m] = -1.0; Z0[m+1:] = -f
            sol = simulate(Z0, mu, 0.3/((1-mu)*f)); ph = phases(sol, mu, Z0)
            show(f"big front A=1 entering fuel f={f:g}", ph, nshow=9)
            show_bw(ph[:9])
            allph += ph; allpairs += alternation(ph)
        summary("fronts", allph, allpairs)
    if part in ("all", "random"):
        rng = np.random.default_rng(1)
        allph, allpairs = [], []
        ntr = 0
        for trial in range(40):
            K = 30
            amp = rng.choice([0.3, 1, 3])
            Z0 = rng.normal(size=K)*np.exp(-0.05*np.arange(K))*amp
            if trial >= 20:   # spiky data: occasional large positive sites (potential blockers)
                spikes = rng.random(K) < 0.15
                Z0[spikes] = np.abs(Z0[spikes])*rng.choice([10, 30, 100])
            sol = simulate(Z0, mu, 6.0)
            if sol.status != 0:
                continue
            ntr += 1
            ph = phases(sol, mu, Z0)
            allph += ph; allpairs += alternation(ph)
        summary(f"random signed data ({ntr} trials, half with large positive spikes)", allph, allpairs)
        top = sorted(allph, key=lambda r: -r['W'])[:8]
        show("random data: the 8 phases with the largest W", top, nshow=8)

def multistep(Z0, mu, T, f, label, nshow=12):
    """Follow a front through constant fuel f: per tip phase, the tip at phase start relative to f."""
    sol = simulate(Z0, mu, T)
    ph = phases(sol, mu, Z0)
    print(f"\n== {label}  (status {sol.status}, t_end {sol.t[-1]:.3g})")
    print("   k    t0        v0/f      ln(v0/f)  ratio of logs | sqrt(mu)X  new tip/cap  D0/R0   preheat u0/f")
    prev = None
    for r in ph[:nshow]:
        lr = np.log(r['v0']/f)
        g = lr/prev if prev not in (None, 0) else np.nan
        u0 = -sol.sol(r['t0'])[r['k']+1] if r['k']+1 < len(Z0) else np.nan
        print(f"  {r['k']:3d} {r['t0']:9.4g} {r['v0']/f:11.4g} {lr:9.3f} {g:9.3f}     | {r['sX']:8.3f} {r.get('cap', np.nan):9.3f} {r['D0']/r['R0']:9.3g} {u0/f:9.3f}")
        prev = lr
    return ph

if __name__ == "__main__" and (len(sys.argv) < 2 or sys.argv[1] in ("all", "multi")):
    mu = MU
    print("\nMulti-step: a front of amplitude 1 behind a configuration, entering constant fuel -f.")
    for f in (1e-4, 1e-6):
        L = 40
        # A: persistent older wake at the boundary (Z_0 = 30)
        Z0 = np.zeros(L); Z0[0] = 30.0; Z0[2] = -1.0; Z0[3:] = -f
        multistep(Z0, mu, 0.06/f, f, f"A: boundary older wake Z_0=30, tip Z_2=-1, fuel f={f:g}")
        # B: interior older wake (Z_4 = 0.3), nothing behind it
        Z0 = np.zeros(L); Z0[4] = 0.3; Z0[6] = -1.0; Z0[7:] = -f
        multistep(Z0, mu, 0.06/f, f, f"B: interior older wake Z_4=0.3, tip Z_6=-1, fuel f={f:g}")
        # C: interior older wake with a protecting comb behind it
        Z0 = np.zeros(L); D = 30.0; G = 4.0*D/mu + 10.0
        Z0[6] = D; Z0[4] = D*G; Z0[2] = D*G**2; Z0[0] = D*G**3; Z0[8] = -1.0; Z0[9:] = -f
        multistep(Z0, mu, 0.06/f, f, f"C: comb Z_6=30 (Z_4,Z_2,Z_0 larger), tip Z_8=-1, fuel f={f:g}")
        # D: no older wake at all
        Z0 = np.zeros(L); Z0[4] = -1.0; Z0[5:] = -f
        multistep(Z0, mu, 0.06/f, f, f"D: no wake, tip Z_4=-1, fuel f={f:g}")
