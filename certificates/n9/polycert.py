"""LP test: psi = r^{-m} * P_{ab}(i,j), P polynomial of total degree d per hub config.
Constraint: -L psi >= D r^{-m} on transient states. Then q(S) <= psi(S) - E_S psi(X_tau).
Bound on N*Q_unif:  sum_starts psi - Phi*psi(fix) - (1-Phi)*psi(ext)  (N * uniform avg)."""
import chain, numpy as np, sys
from scipy.optimize import linprog
from qgrid import q as qexact
def run(n,r,d,verbose=True):
    T=chain.transitions(n)
    mons=[(k,l) for k in range(d+1) for l in range(d+1-k)]
    hubs=[(0,0),(1,0),(0,1),(1,1)]
    var={(h,mn):t for t,(h,mn) in enumerate([(h,mn) for h in hubs for mn in mons])}
    nv=len(var)
    def feat(s):
        i,j,a,b=s; v=np.zeros(nv)
        if s in ((0,0,0,0),(n,n,1,1)): return v
        w=float(r)**(-(i+j+a+b)); w=float(r)**(-(i+j+a+b))
        for mn in mons: v[var[((a,b),mn)]]=w*(i**mn[0])*(j**mn[1])
        return v
    rows=[];rhs=[]
    for s,l in T.items():
        i,j,a,b=s; D=(n*a-i)+(n*b-j)
        fs=feat(s); row=np.zeros(nv)
        for t,c0,c1 in l:
            wgt=c0+c1*r; row+=wgt*(fs-feat(t))
        rows.append(-row); rhs.append(-D*float(r)**(-(i+j+a+b)))   # -(-L psi) <= -D r^-m
    # objective: N * bound
    fix=(n,n,1,1); ext=(0,0,0,0)
    # exact Phi
    N=2*n+2
    starts=[(1,0,0,0)]*n+[(0,1,0,0)]*n+[(0,0,1,0),(0,0,0,1)]
    # Phi via q? compute fixation numerically
    from qsplit import fixprob
    xc,xh=fixprob(n,r); Phi=(2*n*xc+2*xh)/N
    c=sum(feat(s) for s in starts)
    res=linprog(c,A_ub=np.array(rows),b_ub=np.array(rhs),bounds=[(None,None)]*nv,method='highs')
    qc,qh=qexact(n,r); true=2*n*qc+2*qh
    if verbose: print(f"n={n} r={r} d={d}: status={res.status} bound(N*Q)={res.fun if res.status==0 else None}  true N*Q={true:.3e}")
    return res,true
if __name__=="__main__":
    for n in [3,6,10,20]:
        for r in [1.5,3.0]:
            for d in [2,3,4,5]:
                run(n,r,d)
