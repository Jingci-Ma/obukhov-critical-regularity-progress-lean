"""Stage 6 numerics: tip-exposure bound and big-front collapse.

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1}=0), mu=1/4.
For each tip phase of site k (from the flip of k-1 to the flip of k) we record
  X_k = int |Z_k| dt            (exposure of the ignition site k+1)
  W_k = int Z_{k-2}^+ dt        (older-wake term)
  bound = (pi/2 - theta0 + W_k/2)/sqrt(mu),  theta0 = arctan(Z_{k-1}(t0)/(sqrt(mu)|Z_k(t0)|))
and check X_k <= bound (the inequality proved in Obukhov/Exposure.lean).
Also: tip amplitude A_k=|Z_k(t0)|, pre-ignition eps_k=|Z_{k+1}(t0)|/A_k,
next amplitude A_{k+1}=|Z_{k+1}(t1)| and fuel level ahead.
"""
import numpy as np, sys
from scipy.integrate import solve_ivp

def rhs(t, y, mu, K):
    Z = y[:K]
    d = np.empty(3*K)
    d[:K] = mu*np.append(Z[1:]**2, 0.0) - np.concatenate([[0.0], Z[:-1]])*Z
    d[K:2*K] = np.abs(Z)
    d[2*K:] = np.maximum(Z, 0.0)
    return d

def simulate(Z0, mu, T, rtol=1e-11, atol=1e-14):
    K = len(Z0)
    y0 = np.concatenate([Z0, np.zeros(2*K)])
    s = solve_ivp(rhs, [0, T], y0, args=(mu, K), method='LSODA', rtol=rtol, atol=atol)
    return s

def phases(s, mu, Z0):
    K = len(Z0); t = s.t; Y = s.y
    Z = Y[:K]; C = Y[K:2*K]; P = Y[2*K:]
    def interp(row, tt):
        return np.interp(tt, t, row)
    flip = {}
    for k in range(K):
        if Z0[k] < 0:
            idx = np.where(Z[k] >= 0)[0]
            if len(idx):
                j = idx[0]
                # linear interpolation of crossing
                t1 = t[j-1] + (t[j]-t[j-1])*(-Z[k, j-1])/(Z[k, j]-Z[k, j-1])
                flip[k] = t1
    out = []
    for k in sorted(flip):
        if k-1 not in flip or k < 2:
            continue
        t0, t1 = flip[k-1], flip[k]
        if not t0 < t1:
            continue
        # check hypotheses: Z_{k-1} >= 0 on [t0,t1], Z_k<0 on [t0,t1)
        m = (t >= t0) & (t <= t1)
        if np.any(Z[k-1, m] < -1e-12*max(1, np.max(np.abs(Z[:, m])))):
            continue
        X = interp(C[k], t1) - interp(C[k], t0)
        W = interp(P[k-2], t1) - interp(P[k-2], t0)
        zk0 = interp(Z[k], t0); zkm1 = max(interp(Z[k-1], t0), 0.0)
        th0 = np.arctan(zkm1/(np.sqrt(mu)*abs(zk0)))
        bound = (np.pi/2 - th0 + W/2)/np.sqrt(mu)
        A = abs(zk0)
        nxt0 = abs(interp(Z[k+1], t0)) if k+1 < K else np.nan
        nxt1 = abs(interp(Z[k+1], t1)) if k+1 < K else np.nan
        fuel = abs(interp(Z[k+3], t0)) if k+3 < K else np.nan
        out.append(dict(k=k, t0=t0, t1=t1, A=A, eps=nxt0/A, Anext=nxt1, X=X, W=W,
                        bound=bound, grow=nxt1/nxt0, fuel=fuel))
    return out

if __name__ == "__main__":
    mu = 0.25
    print("mu =", mu, " pi/(2 sqrt mu) =", np.pi/2/np.sqrt(mu), " e^that =", np.exp(np.pi/2/np.sqrt(mu)))
    worst = 0.0
    for f in [1e-1, 1e-2, 1e-3, 1e-4]:
        m, K = 4, 60
        Z0 = np.zeros(K); Z0[m] = -1.0; Z0[m+1:] = -f
        TR = 1/((1-mu)*f)
        s = simulate(Z0, mu, 0.35*TR)
        ph = phases(s, mu, Z0)
        print(f"\n== clean big front A=1, uniform fuel f={f:g} (A/f={1/f:g}), status={s.status}, T={0.35*TR:.3g}")
        print("  k     t0        A        A/fuel    eps     A_next/A   X=int|tip|  W=int Z+_{k-2}  bound   X/bound  ignition growth e^X")
        for r in ph[:14]:
            print(f"  {r['k']:3d} {r['t0']:9.4g} {r['A']:9.3e} {r['A']/r['fuel']:9.3g} {r['eps']:8.2e} {r['Anext']/r['A']:9.3e} "
                  f"{r['X']:9.4f} {r['W']:12.4f} {r['bound']:9.4f} {r['X']/r['bound']:7.4f} {r['grow']:9.3g} {np.exp(r['X']):9.3g}")
        worst = max([worst] + [r['X']/r['bound'] for r in ph])
    print("\nmax X/bound over all clean-front phases:", worst)
