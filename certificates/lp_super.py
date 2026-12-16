"""Search for supersolutions h(S) = (1 - r^{-m}(1 + sum_k th_k f_k(S))) / (1 - r^{-N}).
Conditions: (Lh)(S) <= 0 at every transient state, h(empty)=0, h(full)=1.
Then x <= h, so Phi_l <= avg_start h.  Minimise avg_start h and compare to Phi0."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
from chain import transitions

def basis(maxdeg):
    out=[]
    for al in (0,1):
        for be in (0,1):
            for p in range(maxdeg+1):
                for q in range(maxdeg+1-p):
                    if (p,q,al,be)!=(0,0,0,0): out.append((p,q,al,be))
    return out

def fval(f,s):
    p,q,al,be=f; i,j,a,b=s
    return (i**p)*(j**q)*(a if al else 1)*(b if be else 1) if (al==0 or a) and (be==0 or b) else 0.0

def run(n, r, maxdeg=2, sym=True):
    tr=transitions(n); N=2*n+2; full=(n,n,1,1)
    B=basis(maxdeg); K=len(B)
    C=1-r**(-N)
    # h(S) = (1 - r^{-m} - r^{-m} * sum th_k f_k(S))/C  ->  h = h0(S) + sum th_k g_k(S)
    def h0(s): m=sum(s); return (1-r**(-m))/C
    def g(s): m=sum(s); return np.array([-r**(-m)*fval(f,s) for f in B])/C
    A_ub=[]; b_ub=[]
    for s,w in tr.items():
        # L h(s) = sum_t w_st(r) (h(t)-h(s)) <= 0
        row=np.zeros(K); const=0.0
        for t,c0,c1 in w:
            wt=c0+c1*r
            const+=wt*(h0(t)-h0(s)); row+=wt*(g(t)-g(s))
        A_ub.append(row); b_ub.append(-const)
    A_eq=[g(full)]; b_eq=[1-h0(full)]       # h(full)=1 ; h(empty)=0 automatic
    if sym:  # impose A<->B symmetry: coefficient of (p,q,al,be) equals that of (q,p,be,al)
        for k,f in enumerate(B):
            k2=B.index((f[1],f[0],f[3],f[2]))
            if k2>k:
                row=np.zeros(K); row[k]=1; row[k2]=-1; A_eq.append(row); b_eq.append(0)
    starts={(1,0,0,0):n/N,(0,1,0,0):n/N,(0,0,1,0):1/N,(0,0,0,1):1/N}
    cobj=sum(wgt*g(s) for s,wgt in starts.items()); c0=sum(wgt*h0(s) for s,wgt in starts.items())
    res=linprog(cobj,A_ub=np.array(A_ub),b_ub=np.array(b_ub),A_eq=np.array(A_eq),b_eq=np.array(b_eq),
                bounds=[(None,None)]*K,method="highs")
    if res.status!=0: return None, res.message
    phi0=(1-1/r)/(1-r**(-N))
    return (c0+res.fun, phi0), res.x

if __name__=="__main__":
    for n in (2,3,5,8):
        for r in (1.05,1.5,2.0,5.0,30.0):
            for deg in (1,2,3):
                out,x=run(n,r,deg)
                if out is None: print(f"n={n} r={r} deg={deg}: LP {x}"); continue
                ub,phi0=out
                print(f"n={n} r={r:5} deg={deg}: best bound - Phi0 = {ub-phi0:+.3e}  ({'PROVES' if ub<phi0 else 'fails'})")
