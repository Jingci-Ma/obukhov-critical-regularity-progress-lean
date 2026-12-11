"""Stage 8 numerics: a step that starts with a small older wake contracts the front.

Model Z_k' = mu Z_{k+1}^2 - Z_{k-1} Z_k (Z_{-1}=0), mu = 1/4 unless stated.
Tip phase of site k on [b,c]: older wake D = Z_{k-2}, wake P = Z_{k-1} (= 0 at b when the
phase starts at the flip of k-1), tip v = -Z_k > 0, ignition w = -Z_{k+1} >= 0,
site behind the older wake E = Z_{k-3}.  R0 = sqrt(P(b)^2 + mu v(b)^2), I(t) = int_b^t P.

Rigorous inequalities of Stage 8 (Lean: Obukhov/Collapse.lean), checked here on real phases:
  (refill)  D(t) <= D(b) + mu R0 I(t)                       if E, D >= 0
  (decay)   I(t) <= ln(v(b)/v(t))                           always
  (energy)  R(t)^2 >= R0^2 - R0 (2 D(b) I + mu R0 I^2) - 2 mu^2 int_b^t v w^2,  R^2 = P^2 + mu v^2
            (the last term is the energy handed to the ignition site; in the lemma it is bounded by
             2 mu^2 eta^2 V^2 X while w <= eta V.  A three-site version with mu^2 w^2 added to R^2
             would be false: the ignition site leaks energy forward.)
Clean-step contraction (rho0 = D(b)/R0 small): the new tip w(c) is at most
  kappa v(b)/sqrt(mu) + C w(b),  where kappa = e^{-L} and the exposure up to the time where
  v = kappa v(b) is at most Xi/sqrt(mu), Xi = (pi/2)/(1-rho*).
Parts: 'check' (inequalities on the Stage 7 multi-step runs and random data),
       'window' (parameter window: for which rho0 a two-step contraction e^{-L} < mu is available).
Usage: python3 collapse.py PART
"""
import numpy as np, sys
from blocking import simulate, flips, nodes, site, MU

def phase_checks(sol, mu, Z0, rho_c=0.04, kappa=0.2):
    K = len(Z0); sq = np.sqrt(mu)
    flip = flips(sol, Z0)
    rows = []
    for k in sorted(flip):
        if k < 3 or k + 1 >= K:
            continue
        if Z0[k-1] >= 0:
            b = 0.0
        elif k-1 in flip:
            b = flip[k-1]
        else:
            continue
        c = flip[k]
        if not b < c:
            continue
        tt, ww = nodes(sol, b, c)
        Zn = sol.sol(tt)
        nb = len(tt)//8
        # breakpoints (ends of the solver steps): Gauss sums per sub-interval are exact there
        ts = sol.t
        tb = np.concatenate([[b], ts[(ts > b) & (ts < c)], [c]])
        Z = sol.sol(tb)
        Zb, Zc = sol.sol(b), sol.sol(c)
        scale = max(1.0, np.max(np.abs(Zn)))
        E, D, P, v, w = site(Z, k-3), site(Z, k-2), Z[k-1], -Z[k], -Z[k+1]
        En, Dn, Pn, wn = site(Zn, k-3), site(Zn, k-2), Zn[k-1], -Zn[k+1]
        hyp = (np.all(En >= -1e-12*scale) and np.all(Dn >= -1e-12*scale) and
               np.all(Pn >= -1e-12*scale) and np.all(wn >= -1e-12*scale) and
               np.all(E >= -1e-12*scale) and np.all(D >= -1e-12*scale))
        V = -Zb[k]; P0 = max(Zb[k-1], 0.0); D0 = Zb[k-2]; w0 = -Zb[k+1]
        R0 = np.sqrt(P0**2 + mu*V**2)
        Pint = (ww*np.maximum(Pn, 0.0)).reshape(nb, 8).sum(axis=1)
        vint = (ww*(-Zn[k])).reshape(nb, 8).sum(axis=1)
        gint = (ww*(-Zn[k])*Zn[k+1]**2).reshape(nb, 8).sum(axis=1)
        Gv = np.concatenate([[0.0], np.cumsum(gint)])
        I = np.concatenate([[0.0], np.cumsum(Pint)])
        X = np.concatenate([[0.0], np.cumsum(vint)])
        ok = v > 0
        refill = np.max((D - D0 - mu*R0*I)[ok])/R0
        decay = np.max(I[ok] - np.log(V/v[ok]))
        R2 = P**2 + mu*v**2
        energy = np.min(R2 - R0**2 + R0*(2*D0*I + mu*R0*I**2) + 2*mu**2*Gv)/R0**2
        # exposure until the tip has decayed to kappa V
        idx = np.where(v <= kappa*V)[0]
        sXL = sq*X[idx[0]] if len(idx) else sq*X[-1]
        newtip = -Zc[k+1]
        rows.append(dict(k=k, b=b, c=c, V=V, rho0=D0/R0, P0=P0, hyp=hyp, refill=refill,
                         decay=decay, energy=energy, sXL=sXL, sX=sq*X[-1],
                         new=newtip/V, pre=w0/V, clean=(D0/R0 <= rho_c and P0 == 0.0)))
    return rows

def show(label, rows, nshow=10):
    print(f"\n== {label}")
    print("   k     b        V     D0/R0 hyp | refill  decay   energy | sqrt(mu)X to kappa  total | new tip/V  w0/V")
    for r in rows[:nshow]:
        print(f"  {r['k']:3d} {r['b']:8.3g} {r['V']:9.3e} {r['rho0']:8.3g} {'y' if r['hyp'] else 'n'}  |"
              f" {r['refill']:7.1e} {r['decay']:7.1e} {r['energy']:8.1e} | {r['sXL']:8.3f} {r['sX']:12.3f} |"
              f" {r['new']:9.3e} {r['pre']:9.2e}")

def runs(mu):
    out = []
    L = 40
    for f in (1e-4, 1e-6):
        T = 0.06/f
        Z0 = np.zeros(L); Z0[0] = 30.0; Z0[2] = -1.0; Z0[3:] = -f
        out.append((f"A: boundary older wake, f={f:g}", Z0, T))
        Z0 = np.zeros(L); Z0[4] = 0.3; Z0[6] = -1.0; Z0[7:] = -f
        out.append((f"B: interior older wake, f={f:g}", Z0, T))
        Z0 = np.zeros(L); D = 30.0; G = 4.0*D/mu + 10.0
        Z0[6] = D; Z0[4] = D*G; Z0[2] = D*G**2; Z0[0] = D*G**3; Z0[8] = -1.0; Z0[9:] = -f
        out.append((f"C: comb, f={f:g}", Z0, T))
        Z0 = np.zeros(L); Z0[4] = -1.0; Z0[5:] = -f
        out.append((f"D: no wake, f={f:g}", Z0, T))
    rng = np.random.default_rng(8)
    for trial in range(12):
        Kr = 30
        Z0 = rng.normal(size=Kr)*np.exp(-0.05*np.arange(Kr))
        if trial % 2:
            Z0[rng.integers(0, 10)] += 20*rng.random()
        out.append((f"R{trial}: random signed data", Z0, 60.0))
    return out

if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "check"
    mu = MU
    if part == "check":
        allrows = []
        for label, Z0, T in runs(mu):
            sol = simulate(Z0, mu, T)
            rows = phase_checks(sol, mu, Z0)
            allrows += rows
            if not label.startswith("R"):
                show(label, rows)
        good = [r for r in allrows if r['hyp']]
        print(f"\nAll runs: {len(allrows)} tip phases, {len(good)} with E, D, P, w >= 0 (hypotheses of refill/energy).")
        print(f"  max refill excess (D - D0 - mu R0 I)/R0 = {max(r['refill'] for r in good):.3e}  (<= 0 expected)")
        print(f"  max decay excess  I - ln(V/v)           = {max(r['decay'] for r in allrows):.3e}  (<= 0 expected)")
        print(f"  min energy margin / R0^2                = {min(r['energy'] for r in good):.3e}  (>= 0 expected)")
        cl = [r for r in good if r['clean']]
        print(f"  clean phases (D0/R0 <= 0.04, start at a flip): {len(cl)}")
        if cl:
            print(f"    largest sqrt(mu)X until v = V/5: {max(r['sXL'] for r in cl):.3f}"
                  f"   largest new tip / V: {max(r['new'] for r in cl):.3e}"
                  f"   (rigorous: kappa/sqrt(mu) = 0.4 plus C w0/V)")
            big = [r for r in cl if r['pre'] < 1e-3]
            if big:
                print(f"    with w0/V < 1e-3: {len(big)} phases, largest new tip / V = {max(r['new'] for r in big):.3e}")
    elif part == "window":
        print("Parameter window for the clean-step lemma (eta -> 0).")
        print("Feasible: Lam = 1 - 2 rho0 L - mu L^2 > 0 and (rho0 + mu L)^2 < Lam.  Two-step contraction needs e^{-L} < mu.")
        print("   mu    ln(1/mu)  L_max(rho0=0)  max rho0 with L = ln(1/mu)+0.05   best gamma=e^{-L}/mu at rho0=0 (L=0.9 L_max)")
        for m in (0.02, 0.05, 0.1, 0.2, 0.25, 0.4, 0.5, 0.75, 0.9, 1.0):
            Lmax = 1/np.sqrt(m*(1+m))
            L = np.log(1/m) + 0.05
            # largest rho0 with (rho0 + mu L)^2 <= 1 - 2 rho0 L - mu L^2
            a, bq, cq = 1.0, 2*m*L + 2*L, (m*L)**2 - 1 + m*L**2
            disc = bq**2 - 4*a*cq
            r0 = (-bq + np.sqrt(disc))/2 if disc > 0 else np.nan
            L9 = 0.9*Lmax
            print(f"  {m:5.2f} {np.log(1/m):8.3f} {Lmax:10.3f}      {r0:10.4f}                       {np.exp(-L9)/m:8.3f}")
