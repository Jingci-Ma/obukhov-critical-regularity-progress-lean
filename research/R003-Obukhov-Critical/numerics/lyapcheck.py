"""Numerical sanity check of the Lyapunov functional B(t) = sum_k mu^{r_k} Z_k(t)^2,
r_k = length of the initial negative run ending just before k (index 0 preceded by Z_0 = 0).
Prints max over time of B(t) - B(0) (should be <= 0 up to integration error) and the
time-uniform bound mu^L max_t ||Z(t)||^2 <= ||Z0||^2 for bounded-run data."""
import numpy as np, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.integrate import solve_ivp
from obuk import F
def runlen(z):
    r = np.zeros(len(z), dtype=int)
    for k in range(1, len(z)):
        r[k] = r[k-1] + 1 if z[k-1] < 0 else 0
    return r
rng = np.random.default_rng(0)
mu = 0.25
cases = {
  "single run L=16, a=1/4": np.r_[np.zeros(5), -0.25*np.ones(16), np.zeros(10)],
  "random signs, K=60": rng.normal(size=60) / np.arange(1, 61)**0.7,
  "runs of length 6, decaying": np.array([(-1.0 if (k % 7) < 6 else 0.5) / (1 + k/20) for k in range(80)]),
}
for name, Z0 in cases.items():
    r = runlen(Z0); w = mu ** r
    s = solve_ivp(F, [0, 30], Z0, args=(mu,), method='LSODA', rtol=1e-10, atol=1e-13, dense_output=False,
                  t_eval=np.linspace(0, 30, 3001))
    B = (w[:, None] * s.y**2).sum(0)
    L = r.max()
    n2 = (s.y**2).sum(0)
    print(f"{name}: L={L}, max_t(B-B0)/B0 = {(B - B[0]).max()/B[0]:.2e}, "
          f"mu^L*max||Z||^2/||Z0||^2 = {mu**L * n2.max()/n2[0]:.3e}, max||Z||/||Z0|| = {np.sqrt(n2.max()/n2[0]):.3g}")
