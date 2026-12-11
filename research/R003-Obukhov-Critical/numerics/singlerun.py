"""Single negative run of length L with unit critical norm: peak norm and peak time vs L.
Z0_k = -1/sqrt(L) for k in [m, m+L), 0 elsewhere; mu = 0.25. Galerkin truncation with K modes.
First exploration only: rows with L >= 256 are not reliable (values ~1e13, integration breaks down).
Use singlerun2.py for the reported numbers."""
import numpy as np, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.integrate import solve_ivp
from obuk import F
mu = 0.25; m = 5
print("L   K   max||Z||  t_peak  t_peak/sqrt(L)  max sup(-Z)  ||Z(T)||  energy drift")
for L in [1, 4, 16, 64, 256, 1024]:
    K = m + L + 80
    Z0 = np.zeros(K); Z0[m:m+L] = -1/np.sqrt(L)
    T = 12*np.sqrt(L)
    s = solve_ivp(F, [0, T], Z0, args=(mu,), method='RK45', rtol=1e-9, atol=1e-12,
                  max_step=0.05*np.sqrt(L))
    k = np.arange(1, K+1)
    l2 = np.sqrt((s.y**2).sum(0)); E = (mu**k[:, None]*s.y**2).sum(0)
    i = np.argmax(l2); W = np.maximum(-s.y, 0).max(0)
    tail = np.abs(s.y[-10:, :]).max()
    print(f"{L:5d} {K:5d} {l2.max():9.4f} {s.t[i]:8.2f} {s.t[i]/np.sqrt(L):8.3f} {W.max():10.4f} "
          f"{l2[-1]:8.4f} {abs(E[-1]-E[0])/E[0]:.1e}  maxtail={tail:.1e}")
