"""N^2 (Phi0 - Phil) at large n by sparse float solves of the lumped chain, then Richardson in 1/n."""
import numpy as np, scipy.sparse as sps, scipy.sparse.linalg as spl, sys, time
from certify import lumped_system

def gap(n, r):
    reps, rows, levels, cvec = lumped_system(n)
    idx={s:k for k,s in enumerate(reps)}; T=len(reps); N=2*n+2
    I=[];J=[];V=[]; b=np.zeros(T)
    for s in reps:
        offs,(c0,c1)=rows[s]; k=idx[s]
        for t,(a0,a1) in offs.items(): I.append(k); J.append(idx[t]); V.append(a0+a1*r)
        b[k]=c0+c1*r
    M=sps.csr_matrix((V,(I,J)),shape=(T,T))
    x=spl.spsolve(M.tocsc(),b)
    phil=sum(c*x[idx[s]] for s,c in cvec.items())/N
    phi0=(1-1/r)/(1-r**(-N))
    return N*N*(phi0-phil)

if __name__=="__main__":
    rs=[1.1,1.25,1.5,2.0,3.0,5.0,10.0]
    ns=[20,40,80,160]
    print("r      " + "  ".join(f"n={n:<6}" for n in ns) + "   Richardson(3-pt)")
    for r in rs:
        vals=[gap(n,r) for n in ns]
        # assume g + a/n + b/n^2 : fit on last three points
        A=np.array([[1,1/n,1/n**2] for n in ns[1:]]); sol=np.linalg.solve(A,np.array(vals[1:]))
        print(f"{r:<6} " + "  ".join(f"{v:8.5f}" for v in vals) + f"   g~{sol[0]:.5f}", flush=True)
