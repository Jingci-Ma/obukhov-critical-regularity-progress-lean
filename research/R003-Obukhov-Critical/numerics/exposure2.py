"""Stage 6 numerics, part 2: the two angle bounds along tip phases.

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1}=0).  A *tip phase* of site k is an
interval [t0,t1] on which Z_{k-1} >= 0 and Z_k < 0 (t1 = flip time of k; t0 = flip time of
k-1, or 0 if Z_{k-1}(0) >= 0).  With v=|Z_k|, P=Z_{k-1}, u=|Z_{k+1}|, n=Z_{k+2}:
 (i)  tip angle   theta=arctan(P/(sqrt(mu) v)):  sqrt(mu) int v <= pi/2 - theta0 + (1/2) int Z_{k-2}^+
 (ii) pair angle  phi=arctan(sqrt(mu) u/v)    :  sqrt(mu) int u <= pi/2 - phi0   + (mu/2) int n^2/u
      ((ii) needs Z_{k+1} < 0 on the phase.)
 chain: V_{k+2}(end of phase k+1) <= V_{k+2}(start of phase k) * exp(int_k u + int_{k+1} |Z_{k+1}|)
        <= V_{k+2}(start of phase k) * exp((pi - phi0 + (mu/2)leak_k + W_{k+1}/2)/sqrt(mu)).
Integrals are carried as extra ODE state variables.
"""
import numpy as np, sys
from scipy.integrate import solve_ivp

def rhs(t, y, mu, K):
    Z = y[:K]
    d = np.empty(4*K)
    d[:K] = mu*np.append(Z[1:]**2, 0.0) - np.concatenate([[0.0], Z[:-1]])*Z
    d[K:2*K] = np.abs(Z)                       # int |Z_k|
    d[2*K:3*K] = np.maximum(Z, 0.0)            # int Z_k^+
    nxt = np.append(Z[1:]**2, 0.0)             # Z_{k+1}^2
    with np.errstate(divide='ignore', invalid='ignore'):
        lk = np.where(Z < 0, nxt/np.maximum(-Z, 1e-300), 0.0)
    d[3*K:] = lk                               # int Z_{k+1}^2/|Z_k| over {Z_k<0}
    return d

def simulate(Z0, mu, T, rtol=1e-11, atol=1e-14, npts=None):
    # npts: if given, store the solution on a uniform grid (memory); integrals are state
    # variables, so values at flip times are interpolated from that grid.
    K = len(Z0)
    y0 = np.concatenate([Z0, np.zeros(3*K)])
    te = None if npts is None else np.linspace(0, T, npts)
    return solve_ivp(rhs, [0, T], y0, args=(mu, K), method='LSODA', rtol=rtol, atol=atol, t_eval=te)

def analyse(s, mu, Z0):
    K = len(Z0); t = s.t; Y = s.y
    Z = Y[:K]; C = Y[K:2*K]; Pp = Y[2*K:3*K]; Lk = Y[3*K:]
    I = lambda row, tt: np.interp(tt, t, row)
    sq = np.sqrt(mu)
    flip = {}
    for k in range(K):
        if Z0[k] < 0:
            idx = np.where(Z[k] >= 0)[0]
            if len(idx):
                j = idx[0]
                flip[k] = t[j-1] + (t[j]-t[j-1])*(-Z[k, j-1])/(Z[k, j]-Z[k, j-1])
    ph = {}
    for k in sorted(flip):
        if k == 0:
            t0 = 0.0
        elif Z0[k-1] >= 0:
            t0 = 0.0
        elif k-1 in flip:
            t0 = flip[k-1]
        else:
            continue
        t1 = flip[k]
        if not t0 < t1:
            continue
        m = (t >= t0) & (t <= t1)
        scale = max(1.0, np.max(np.abs(Z[:, m])))
        if k >= 1 and np.any(Z[k-1, m] < -1e-12*scale):
            continue
        r = dict(k=k, t0=t0, t1=t1)
        v0 = abs(I(Z[k], t0)); P0 = max(I(Z[k-1], t0), 0.0) if k >= 1 else 0.0
        r['A'] = v0
        r['X'] = I(C[k], t1) - I(C[k], t0)
        r['W'] = (I(Pp[k-2], t1) - I(Pp[k-2], t0)) if k >= 2 else 0.0
        r['th0'] = np.arctan(P0/(sq*v0))
        r['bi'] = (np.pi/2 - r['th0'] + r['W']/2)/sq
        if k+1 < K and np.all(Z[k+1, m] < 0):
            u0 = abs(I(Z[k+1], t0))
            r['Xu'] = I(C[k+1], t1) - I(C[k+1], t0)
            r['leak'] = I(Lk[k+1], t1) - I(Lk[k+1], t0)
            r['phi0'] = np.arctan(sq*u0/v0)
            r['bii'] = (np.pi/2 - r['phi0'] + mu*r['leak']/2)/sq
            r['u0'] = u0
        if k+2 < K:
            r['V2_0'] = -I(Z[k+2], t0)   # site k+2 at start of phase k
        ph[k] = r
    chains = []
    for k in sorted(ph):
        if k+1 in ph and 'bii' in ph[k] and abs(ph[k+1]['t0']-ph[k]['t1']) < 1e-9*max(1, ph[k]['t1']) and k+2 < K:
            a, b = ph[k], ph[k+1]
            tend = b['t1']
            V2end = -I(Z[k+2], tend)
            expo = a['Xu'] + b['X']
            bound = (np.pi - a['phi0'] + mu*a['leak']/2 + b['W']/2)/sq
            chains.append(dict(k=k, ratio=V2end/a['V2_0'] if a['V2_0'] > 0 else np.nan,
                               expo=expo, bound=bound, pure=np.pi/sq,
                               corrW=b['W']/(2*sq), corrL=sq*a['leak']/2))
    return ph, chains

def report(name, ph, chains, nshow=12, mu=0.25):
    print(f"\n== {name}")
    print("  k      t0         A      X=int|Z_k|  bound(i)  X/b(i)  | int|Z_k+1|  bound(ii)  /b(ii)  leak-term  W-term")
    for k in sorted(ph)[:nshow]:
        r = ph[k]
        # leak-term = (mu/2) leak / sqrt(mu) = (sqrt(mu)/2) leak ; W-term = W / (2 sqrt(mu))
        s2 = (f"{r['Xu']:10.4f} {r['bii']:10.4f} {r['Xu']/r['bii']:7.4f} {np.sqrt(mu)*r['leak']/2:9.4f}"
              if 'bii' in r else "        --")
        print(f"  {k:3d} {r['t0']:9.4g} {r['A']:10.3e} {r['X']:10.4f} {r['bi']:9.4f} {r['X']/r['bi']:7.4f}  | {s2} {r['W']/(2*np.sqrt(mu)):8.4f}")
    if chains:
        print("  chain (site k+2 over phases k,k+1): growth ratio, exponent, bound, pi/sqrt(mu), W-corr, leak-corr")
        for c in chains[:nshow]:
            print(f"    k={c['k']:3d} growth={c['ratio']:9.3f} e^expo={np.exp(c['expo']):9.3f} expo={c['expo']:7.4f} bound={c['bound']:7.4f} (pure {c['pure']:.4f}, +W {c['corrW']:.4f}, +leak {c['corrL']:.4f})")

if __name__ == "__main__":
    mu = 0.25
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    worst = dict(i=0.0, ii=0.0, ch=0.0)
    def upd(ph, chains):
        for r in ph.values():
            worst['i'] = max(worst['i'], r['X']/r['bi'])
            if 'bii' in r:
                worst['ii'] = max(worst['ii'], r['Xu']/r['bii'])
        for c in chains:
            worst['ch'] = max(worst['ch'], c['expo']/c['bound'])
    if part in ("all", "steady"):
        # (a) steady front in decaying fuel
        K = 120; k = np.arange(1, K+1).astype(float); Z0 = -k**-0.6
        s = simulate(Z0, mu, 14.0, rtol=1e-10, atol=1e-13, npts=28001); ph, ch = analyse(s, mu, Z0); upd(ph, ch)
        report("fuel -k^-0.6, K=120, T=14 (steady front), phases 40-51",
               {kk: ph[kk] for kk in sorted(ph) if 40 <= kk < 52}, [c for c in ch if 40 <= c['k'] < 52])
    if part in ("all", "big"):
        for f in [1e-2, 1e-3, 1e-4]:
            m, K = 4, 40
            Z0 = np.zeros(K); Z0[m] = -1.0; Z0[m+1:] = -f
            s = simulate(Z0, mu, 0.3/((1-mu)*f)); ph, ch = analyse(s, mu, Z0); upd(ph, ch)
            report(f"clean big front A=1 in fuel f={f:g}", ph, ch, nshow=8)
    if part in ("all", "random"):
        rng = np.random.default_rng(1)
        nphase = 0; nii = 0; nch = 0; ntr = 0
        for trial in range(30):
            K = 30
            Z0 = rng.normal(size=K)*np.exp(-0.05*np.arange(K))*rng.choice([0.3, 1, 3])
            s = simulate(Z0, mu, 6.0, rtol=1e-10, atol=1e-13, npts=30001)
            if s.status != 0:
                continue
            ntr += 1
            ph, ch = analyse(s, mu, Z0); upd(ph, ch); nphase += len(ph)
            nii += sum('bii' in r for r in ph.values()); nch += len(ch)
        print(f"\nrandom signed data: {ntr} trials, {nphase} tip phases ((ii) applicable in {nii}, chains {nch})")
    print("max ratios (", part, "):  (i) X/bound =", round(worst['i'], 4),
          "  (ii) =", round(worst['ii'], 4), "  chain =", round(worst['ch'], 4))
