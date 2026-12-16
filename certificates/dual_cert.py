"""LP: find g(i,j,a,b) = sum_{p+q<=d} c_{ab,pq} i^p j^q (symmetric under (i,j,a,b)->(j,i,b,a))
with  L g (s) - (|s| - N Phi0) >= margin  for all dual states s;  maximise margin."""
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
from dual_lumped import dual_rates, states
def run(n, r, d):
    S=states(n); N=2*n+2
    phi0=(1-1/r)/(1-r**(-N)); c0=N*phi0
    mons=[(p,q) for p in range(d+1) for q in range(d+1-p)]
    keys=[(a,b,p,q) for a in (0,1) for b in (0,1) for (p,q) in mons]
    kidx={k:t for t,k in enumerate(keys)}; K=len(keys)
    def gvec(s):
        i,j,a,b=s; v=np.zeros(K)
        for (p,q) in mons: v[kidx[(a,b,p,q)]]=float(i)**p*float(j)**q
        return v
    rr=Fr(r).limit_denominator(1000)
    A_ub=[]; b_ub=[]
    for s in S:
        Lv=np.zeros(K)
        for t,w in dual_rates(n,rr,s).items():
            Lv+=float(w)*(gvec(t)-gvec(s))
        # Lg - |s| + c0 >= m   <=>  -Lv.c + m <= c0 - |s|
        A_ub.append(np.append(-Lv,1.0)); b_ub.append(c0-sum(s))
    # symmetry constraints
    A_eq=[]; b_eq=[]
    for (a,b,p,q) in keys:
        k2=(b,a,q,p)
        if kidx[k2]>kidx[(a,b,p,q)]:
            row=np.zeros(K+1); row[kidx[(a,b,p,q)]]=1; row[kidx[k2]]=-1; A_eq.append(row); b_eq.append(0)
    A_ub=np.array(A_ub); sc=np.abs(A_ub).max(axis=1)
    bounds=[(-1e6,1e6)]*K+[(None,1.0)]
    res=linprog(np.append(np.zeros(K),-1.0),A_ub=A_ub/sc[:,None],b_ub=np.array(b_ub)/sc,
                A_eq=np.array(A_eq) if A_eq else None,b_eq=np.array(b_eq) if b_eq else None,bounds=bounds,method="highs")
    if res.status!=0: return None, res.message
    # recompute true minimum margin (unscaled)
    c=res.x[:K]
    marg=min(sum(float(w)*(gvec(t)-gvec(s))@c for t,w in dual_rates(n,rr,s).items()) - sum(s) + c0 for s in S)
    return marg, c
if __name__=="__main__":
    for d in (1,2,3):
        row=[]
        for n,r in ((3,1.5),(6,2.0),(10,1.2),(10,3.0),(20,2.0)):
            m,_=run(n,r,d)
            row.append(f"n={n},r={r}: {'%+.2e'%m if m is not None else 'fail'}")
        print(f"deg {d}: "+"  ".join(row), flush=True)
