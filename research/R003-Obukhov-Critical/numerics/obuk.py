import numpy as np, sys
from scipy.integrate import solve_ivp
def F(t,Z,mu):
    d = mu*np.append(Z[1:]**2,0.0)
    d -= np.concatenate([[0.0],Z[:-1]])*Z
    return d
def run(Z0,mu,T,rtol=1e-10):
    K=len(Z0)
    ev=lambda t,Z,mu: np.sum(Z**2)-1e12; ev.terminal=True
    s=solve_ivp(F,[0,T],Z0,args=(mu,),method='RK45',rtol=rtol,atol=1e-12,dense_output=False,events=ev,max_step=0.05)
    return s
def stats(s,mu):
    Z=s.y; K=Z.shape[0]; k=np.arange(1,K+1)
    l2=np.sqrt((Z**2).sum(0)); E=(mu**k[:,None]*Z**2).sum(0)
    return l2,E
if __name__=="__main__":
    mu=0.25
    for name,Zf in [("const -1 (Besov)",lambda k: -np.ones_like(k,dtype=float)),
                    ("-k^-0.6",lambda k: -k**-0.6),
                    ("-1/(sqrt k log(k+1))",lambda k: -1/np.sqrt(k)/np.log(k+1)),
                    ("-k^-0.4 (not l2)",lambda k: -k**-0.4)]:
        print("==",name)
        for K in [20,40,80,160]:
            k=np.arange(1,K+1).astype(float); Z0=Zf(k)
            s=run(Z0,mu,30.0)
            l2,E=stats(s,mu)
            i=np.argmax(l2)
            print(f" K={K:4d} l2(0)={l2[0]:.3f} max l2={l2.max():.4g} at t={s.t[i]:.3f}  l2(T)={l2[-1]:.3g} Tend={s.t[-1]:.2f} Erel={abs(E[-1]-E[0])/E[0]:.1e}")
