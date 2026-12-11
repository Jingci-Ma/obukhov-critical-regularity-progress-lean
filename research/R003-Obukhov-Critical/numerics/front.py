import numpy as np, sys
from scipy.integrate import solve_ivp
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from obuk import F
mu=float(sys.argv[1]); p=float(sys.argv[2]); K=int(sys.argv[3]); T=float(sys.argv[4])
k=np.arange(1,K+1).astype(float); Z0=-k**-p
ts=np.linspace(0,T,41)
s=solve_ivp(F,[0,T],Z0,args=(mu,),method='RK45',rtol=1e-9,atol=1e-12,t_eval=ts,max_step=0.05)
for i,t in enumerate(s.t):
    Z=s.y[:,i]; j=np.argmax(abs(Z)); A=abs(Z[j])
    print(f"t={t:7.2f} l2={np.sqrt((Z**2).sum()):9.3f} front k={j+1:4d} A={A:9.3f} fuel={(j+1)**-p:.4f} A/fuel={A/(j+1)**-p:8.2f} sumNeg2={np.sqrt((np.minimum(Z,0)**2).sum()):.3f}")
