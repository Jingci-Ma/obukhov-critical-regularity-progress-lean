"""Check of singlerun.py: tolerance dependence, solver status, location of the peak.
Modes above the support stay exactly zero, so the truncation is exact here."""
import numpy as np, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.integrate import solve_ivp
from obuk import F
mu = 0.25; m = 5
for L in [8, 16, 24, 32, 48, 64]:
    for rtol in [1e-8, 1e-11]:
        K = m + L + 2
        Z0 = np.zeros(K); Z0[m:m+L] = -1/np.sqrt(L)
        T = 3*np.sqrt(L)
        s = solve_ivp(F, [0, T], Z0, args=(mu,), method='DOP853', rtol=rtol, atol=1e-14)
        l2 = np.sqrt((s.y**2).sum(0)); i = np.argmax(l2)
        kk = np.argmax(np.abs(s.y[:, i]))
        print(f"L={L:3d} rtol={rtol:.0e} status={s.status} peak={l2.max():.6e} log(peak)/L={np.log(l2.max())/L:.3f} "
              f"t_peak/sqrt(L)={s.t[i]/np.sqrt(L):.4f} argmax k-m={kk-m} sign={np.sign(s.y[kk,i]):+.0f} final={l2[-1]:.4f}")
