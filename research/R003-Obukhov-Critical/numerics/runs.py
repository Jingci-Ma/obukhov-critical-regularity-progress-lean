import numpy as np, sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from scipy.integrate import solve_ivp
from obuk import F
mu=0.25; K=240
for L in [1,2,3,4,6,8,10,12,16]:
    k=np.arange(K); Z0=np.where((k%(L+1))<L, -1.0, 0.0)*(1.0/(1+k/40.0))  # decaying amplitude so l2
    s=solve_ivp(F,[0,12],Z0,args=(mu,),rtol=1e-9,atol=1e-12,max_step=0.02)
    l2=np.sqrt((s.y**2).sum(0)); W=np.maximum(-s.y,0).max(0)
    print(f"L={L:3d} |Z0|={l2[0]:.2f} max|Z|={l2.max():.4g} max sup W={W.max():.4g} min over all coords of Z(T)>= -? {s.y[:,-1].min():.3g}")
