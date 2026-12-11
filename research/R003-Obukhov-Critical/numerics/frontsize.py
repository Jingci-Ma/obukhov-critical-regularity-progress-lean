"""Does a negative front forget its initial size? (evidence only)
Fuel Z0_k = -k^(-p) (k = 1..K, l2 for p > 1/2); the first k1 shells are multiplied by A.
Reports, at several times, the position j of max|Z|, the ratio r = |Z_j| / fuel_j(0), and
rR = |Z_j| / fuel_j(t), where fuel_j(t) = a_j / (1 - (1-mu) a_j t) is the fuel after independent
Riccati growth (a_j = j^(-p)), and t/T_R = (1-mu) a_j t (front arrival time over local Riccati time).
Usage: python frontsize.py mu p K T k1 A1 A2 ..."""
import numpy as np, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.integrate import solve_ivp
from obuk import F
mu = float(sys.argv[1]); p = float(sys.argv[2]); K = int(sys.argv[3]); T = float(sys.argv[4])
k1 = int(sys.argv[5]); As = [float(x) for x in sys.argv[6:]]
k = np.arange(1, K + 1).astype(float); fuel = k ** -p
ts = np.linspace(0, T, 13)
for A in As:
    Z0 = -fuel.copy(); Z0[:k1] *= A
    s = solve_ivp(F, [0, T], Z0, args=(mu,), method='LSODA', rtol=1e-8, atol=1e-11, t_eval=ts)
    row = []
    for i, t in enumerate(s.t):
        Z = s.y[:, i]; neg = np.maximum(-Z, 0); j = int(np.argmax(neg))
        g = 1 - (1 - mu) * fuel[j] * t
        rR = neg[j] * g / fuel[j] if g > 0 else float('inf')
        row.append(f"t={t:5.1f}:k={j+1:3d},r={neg[j]/fuel[j]:7.1f},rR={rR:6.1f},t/TR={1-g:.2f}")
    print(f"A={A:7.0f} status={s.status} edge={np.abs(s.y[-5:, -1]).max():.1e}")
    for r in row[1::2]:
        print("   " + r)
