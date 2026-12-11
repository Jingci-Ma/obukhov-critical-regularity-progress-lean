"""Stage 11, part 2: one long chain with power-law (critical) or geometric fuel.

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1} = 0), mu = 1/4, K sites.
Datum (start D of chain.py): unit tip Z_4 = -1, fuel Z_k = -f_k on sites 5 .. K-1, i = k - 5,
  pow:  f_k = 1e-2 (i+1)^-p   in H^alpha (Z in l^2) for p > 1/2, and in no H^s with s > alpha
  geo:  f_k = 1e-2 rho^i      in H^s for some s > alpha (control)
The run stops when site K-6 flips.  For each site j whose tip phase starts at the flip of j-1 (time b_j):
  V/f     |Z_j(b_j)| / |Z_j(0)|           front over the initial fuel of the same site
  V       |Z_j(b_j)|                        tip amplitude in the critical variables
  norm    ||Z(b_j)||                        critical norm (l^2 norm of Z)
  b/tau   b_j (1 - mu) f_j                  arrival time over the Riccati time 1/((1-mu) f_j) of the fuel at j
  dur*V   (flip of j - b_j) * V
  C_j     int_0^{t_j} (Z_j)^-  and its parts: before the flip of j-2 (fuel), tip phase of j-1 (ign),
          own tip phase (tip); as in chain.py.  By site_exposure_bound (Obukhov/Tail.lean)
          |Z_{j+1}(t_j)| <= sqrt(T_{j+1}(Z(0))) e^{C_j}; bound/V is that bound over the observed new tip.
Slopes of V/f and ln(V/f) in j are fitted on windows of 20 sites.
Usage: python3 critical.py KIND PAR K      e.g.  python3 critical.py pow 0.75 200
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from blocking import rhs, flips, nodes, MU, flip_event

mu = MU


def tailE(z, j):
    return sum(mu**(k - j)*z[k]**2 for k in range(j, len(z)))


def run(kind, par, K, f0=1e-2):
    Z0 = np.zeros(K)
    Z0[4] = -1.0
    i = np.arange(K - 5)
    Z0[5:] = -(f0*par**i if kind == 'geo' else f0*(i + 1.0)**(-par))
    sol = solve_ivp(rhs, [0, 1e14], Z0, args=(mu,), method='LSODA', rtol=1e-10, atol=1e-30,
                    dense_output=True, events=[flip_event(K - 6)])
    fl = flips(sol, Z0)
    rows = []
    for j in sorted(fl):
        if j - 2 not in fl or j - 1 not in fl or j + 1 >= K:
            continue
        b, tj = fl[j-1], fl[j]
        parts = []
        for lo, hi in ((0.0, fl[j-2]), (fl[j-2], b), (b, tj)):
            gn, gw = nodes(sol, lo, hi)
            parts.append(np.sum(gw*np.maximum(-sol.sol(gn)[j], 0)))
        Zb = sol.sol(b)
        V = -Zb[j]
        f = -Z0[j]
        Vnew = abs(sol.sol(tj)[j+1])
        rows.append(dict(j=j, A=V/f, V=V, norm=np.linalg.norm(Zb), bt=b*(1 - mu)*f, durV=(tj - b)*V,
                         C=sum(parts), parts=parts, bV=np.sqrt(tailE(Z0, j + 1))*np.exp(sum(parts))/Vnew))
    return Z0, sol, rows


if __name__ == "__main__":
    kind, par, K = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    Z0, sol, rows = run(kind, par, K)
    print(f"Stage 11 critical chain: mu = 1/4, K = {K}, {'power fuel p' if kind == 'pow' else 'geometric fuel rho'} = {par},"
          f" ||Z(0)|| = {np.linalg.norm(Z0):.6g}")
    print(f"run stopped at the flip of site {K-6}, t = {sol.t[-1]:.6g}; {len(rows)} sites tabulated")
    print("    j      V/f          V      norm   b/tau  dur*V     C_j    fuel     ign     tip  bound/V")
    for n, r in enumerate(rows):
        if r['j'] % 5 == 0 or n == 0 or n == len(rows) - 1:
            print(f"  {r['j']:3d} {r['A']:8.5g} {r['V']:10.5g} {r['norm']:9.5g} {r['bt']:7.4f} {r['durV']:6.3f}"
                  f" {r['C']:7.4f} {r['parts'][0]:7.4f} {r['parts'][1]:7.4f} {r['parts'][2]:7.4f} {r['bV']:8.4f}")
    js = np.array([r['j'] for r in rows])
    A = np.array([r['A'] for r in rows])
    print("windows of 20 sites:  slope of V/f   slope of ln(V/f)   slope of the fuel part of C_j")
    for lo in range(10, K - 6, 20):
        m = (js >= lo) & (js < lo + 20)
        if m.sum() >= 10:
            fu = np.array([r['parts'][0] for r in rows])[m]
            print(f"  sites {lo:3d}-{lo+19:3d}: {np.polyfit(js[m], A[m], 1)[0]:10.4f} {np.polyfit(js[m], np.log(A[m]), 1)[0]:14.5f}"
                  f" {np.polyfit(js[m], fu, 1)[0]:18.5f}")
    V = np.array([r['V'] for r in rows])
    nrm = np.array([r['norm'] for r in rows])
    iV, iN = int(np.argmin(V)), int(np.argmin(nrm))
    print(f"smallest V = {V[iV]:.5g} at site {js[iV]}; last V = {V[-1]:.5g} at site {js[-1]}")
    print(f"smallest norm at a flip = {nrm[iN]:.5g} at site {js[iN]}; last = {nrm[-1]:.5g}")
    print(f"ign + tip parts of C_j over the last 20 sites: {min(sum(r['parts'][1:]) for r in rows[-20:]):.4f}"
          f" to {max(sum(r['parts'][1:]) for r in rows[-20:]):.4f}")
    print(f"bound/V over all sites: {min(r['bV'] for r in rows):.4f} to {max(r['bV'] for r in rows):.4f}")
