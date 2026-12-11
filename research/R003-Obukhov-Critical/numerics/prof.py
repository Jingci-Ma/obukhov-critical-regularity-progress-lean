import numpy as np, sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from obuk import run, stats
mu=0.25; K=80; k=np.arange(1,K+1).astype(float)
Z0=-k**-0.6
s=run(Z0,mu,10.0)
l2,E=stats(s,mu)
for tt in [0,1,1.5,2,2.2,2.4,2.6,3,4,6,10]:
    i=np.argmin(abs(s.t-tt)); Z=s.y[:,i]
    neg=np.where(Z<0)[0]
    print(f"t={s.t[i]:.2f} l2={l2[i]:.3g} #neg={len(neg)} minneg_k={neg.min()+1 if len(neg) else None} argmax|Z|={np.argmax(abs(Z))+1} Z[:8]=",np.round(Z[:8],2))
