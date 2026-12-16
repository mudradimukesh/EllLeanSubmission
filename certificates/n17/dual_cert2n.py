"""Certificate g = sum of Moran-type 1D Poisson solutions (on |s| and on clique count) + low-degree corrections."""
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
from math import comb
from numpy.polynomial.legendre import legval
def LP(k,x):
    c=[0]*k+[1]
    return float(legval(x,c))
from dual_lumped import dual_rates, states
def moran_g0(M, r):
    """Exact Poisson solution on the complete graph K_M dual (birth-death on k=1..M): L g0 = k - E_pi k."""
    up=lambda k: (r-1)*k*(M-k)/(M-1); pi=np.array([comb(M,k)*(r-1)**k for k in range(1,M+1)]); pi/=pi.sum()
    ks=np.arange(1,M+1); c=pi@ks
    g=np.zeros(M+2)   # g[k] for k=1..M (index k)
    cum=0.0
    for k in range(1,M):
        cum+=pi[k-1]*(k-c)
        g[k+1]=g[k] - cum/(pi[k-1]*up(k))
    return g
def run(n, r, d, extra=True):
    S=states(n); N=2*n+2; phi0=(1-1/r)/(1-r**(-N)); c0=N*phi0
    gN=moran_g0(N,r); g2n=moran_g0(2*n,r)
    mons=[(p,q) for p in range(d+1) for q in range(d+1-p)]
    keys=[('poly',a,b,p,q) for a in (0,1) for b in (0,1) for (p,q) in mons]
    # Moran basis functions (with hub-config-dependent multipliers)
    for a in (0,1):
        for b in (0,1):
            keys.append(('gN',a,b)); keys.append(('g2n',a,b))
    kidx={k:t for t,k in enumerate(keys)}; K=len(keys)
    def gvec(s):
        i,j,a,b=s; v=np.zeros(K)
        x=2*i/n-1; y=2*j/n-1
        for (p,q) in mons: v[kidx[('poly',a,b,p,q)]]=LP(p,x)*LP(q,y)
        m=i+j+a+b; v[kidx[('gN',a,b)]]=gN[m]
        z=i+j; v[kidx[('g2n',a,b)]]=g2n[z] if z>=1 else g2n[1]
        return v
    rr=Fr(r).limit_denominator(1000)
    colscale=np.zeros(K)
    for s_ in S: colscale=np.maximum(colscale, np.abs(gvec(s_)))
    colscale[colscale==0]=1.0
    _g=gvec
    gvec=lambda s_: _g(s_)/colscale
    A_ub=[];b_ub=[]
    for s in S:
        Lv=np.zeros(K)
        for t,w in dual_rates(n,rr,s).items(): Lv+=float(w)*(gvec(t)-gvec(s))
        A_ub.append(np.append(-Lv,1.0)); b_ub.append(c0-sum(s))
    A_eq=[];b_eq=[]
    for k in keys:
        if k[0]=='poly': k2=('poly',k[2],k[1],k[4],k[3])
        else: k2=(k[0],k[2],k[1])
        if kidx[k2]>kidx[k]:
            row=np.zeros(K+1); row[kidx[k]]=1; row[kidx[k2]]=-1; A_eq.append(row); b_eq.append(0)
    A_ub=np.array(A_ub); sc=np.abs(A_ub).max(axis=1)
    res=linprog(np.append(np.zeros(K),-1.0),A_ub=A_ub/sc[:,None],b_ub=np.array(b_ub)/sc,
                A_eq=np.array(A_eq),b_eq=np.array(b_eq),bounds=[(-1e8,1e8)]*K+[(None,1.0)],method="highs")
    if res.status!=0: return None
    c=res.x[:K]
    return min(sum(float(w)*(gvec(t)-gvec(s))@c for t,w in dual_rates(n,rr,s).items())-sum(s)+c0 for s in S)
if __name__=="__main__":
    for d in (0,1,2,3):
        row=[]
        for n,r in ((3,1.5),(6,2.0),(10,1.2),(10,3.0),(20,2.0)):
            m=run(n,r,d); row.append(f"n={n},r={r}: {'%+.2e'%m if m is not None else 'fail'}")
        print(f"Moran parts + deg {d}: "+"  ".join(row), flush=True)
