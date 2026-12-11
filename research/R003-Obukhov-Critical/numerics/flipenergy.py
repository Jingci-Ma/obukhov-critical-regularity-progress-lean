"""Moving-frame energy bookkeeping for a front (evidence only).
For an initially negative site i let tau_i be its flip time (first time Z_i >= 0).
Tail energy T_j(t) = sum_{k>=j} mu^(k-j) Z_k(t)^2 is nonincreasing once Z_{j-1} >= 0 (Lean: the
lyap_le identity), with loss rate 2 Z_{j-1} Z_j^2. Between flips:
   T_{i+1}(tau_{i+1}) = T_{i+1}(tau_i) - D_i * T_{i+1}(tau_i),  D_i = loss fraction,
   T_{i+2}(tau_{i+1}) = T_{i+1}(tau_{i+1}) / mu  (since Z_{i+1}(tau_{i+1}) = 0).
So the per-flip amplitude factor is G_i = sqrt((1 - D_i)/mu): the front grows iff D_i < 1 - mu.
Prints D_i, G_i and the ratio A/f (front amplitude over Riccati-grown fuel at the front) at the flips.
Usage: python flipenergy.py mu p K T A"""
import numpy as np, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.integrate import solve_ivp
from obuk import F
mu = float(sys.argv[1]); p = float(sys.argv[2]); K = int(sys.argv[3]); T = float(sys.argv[4]); A = float(sys.argv[5])
k = np.arange(1, K + 1).astype(float); fuel = k ** -p
Z0 = -fuel.copy(); Z0[:20] *= A
ts = np.linspace(0, T, int(T / 0.002) + 1)
s = solve_ivp(F, [0, T], Z0, args=(mu,), method='LSODA', rtol=1e-9, atol=1e-12, t_eval=ts)
Y = s.y; t = s.t
def tail(j, n):  # T_j at time index n (0-based site j)
    w = mu ** np.arange(K - j)
    return float((w * Y[j:, n] ** 2).sum())
flip = {}
for i in range(K):
    idx = np.where(Y[i] >= 0)[0]
    if len(idx) and Y[i, 0] < 0:
        flip[i] = idx[0]
rows = []
for i in sorted(flip):
    if i + 1 not in flip or i + 2 >= K - 5:
        continue
    n0, n1 = flip[i], flip[i + 1]
    if n1 <= n0:
        continue
    E0 = tail(i + 1, n0)
    loss = np.trapezoid(2 * Y[i, n0:n1 + 1] * Y[i + 1, n0:n1 + 1] ** 2, t[n0:n1 + 1])
    D = loss / E0
    G = np.sqrt(tail(i + 2, n1) / E0)
    a = fuel[i + 2]; g = 1 - (1 - mu) * a * t[n0]
    f = a / g if g > 0 else np.inf
    Amp = np.abs(Y[i + 1:i + 3, n0]).max()
    rows.append((i + 1, t[n0], D, G, Amp / f))
print(f"mu={mu} p={p} K={K} T={T} A={A}: {len(rows)} flips;  1-mu = {1-mu}")
print(" site   t_flip    D_i     G_i    A/f(Riccati)")
for r in rows[::max(1, len(rows) // 25)]:
    print(f" {r[0]:4d} {r[1]:8.3f} {r[2]:7.3f} {r[3]:7.3f} {r[4]:9.1f}")
arr = np.array([r[2:] for r in rows])
late = arr[len(arr) // 3:]
print(f"late flips: mean D = {late[:,0].mean():.3f}, mean G = {late[:,1].mean():.3f}, "
      f"geometric-mean G = {np.exp(np.log(late[:,1]).mean()):.4f}, corr(log A/f, D) = "
      f"{np.corrcoef(np.log(arr[:,2]), arr[:,0])[0,1]:.2f}")
