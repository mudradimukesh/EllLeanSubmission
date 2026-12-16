"""LP over potentials h = (1 - r^{-m}(1 + psi))/C,  psi = phi_ab(k) + (i-j) chi_ab(k) + (i-j)^2 om_ab(k), k=i+j.
Variables: one value per (a,b,k) for each of phi, chi, om. Exact chain constraints Lh <= 0."""
import numpy as np, sys
from scipy.optimize import linprog
from chain import transitions

def run(n, r, use_chi=True, use_om=True):
    tr=transitions(n); N=2*n+2; full=(n,n,1,1); C=1-r**(-N)
    keys=[]
    for a in (0,1):
        for b in (0,1):
            for k in range(2*n+1):
                keys.append(('phi',a,b,k))
                if use_chi: keys.append(('chi',a,b,k))
                if use_om: keys.append(('om',a,b,k))
    idx={kk:t for t,kk in enumerate(keys)}; K=len(keys)
    def g(s):
        i,j,a,b=s; k=i+j; m=k+a+b; v=np.zeros(K); f=-r**(-m)/C
        v[idx[('phi',a,b,k)]]=f
        if use_chi: v[idx[('chi',a,b,k)]]=f*(i-j)
        if use_om: v[idx[('om',a,b,k)]]=f*(i-j)**2
        return v
    def h0(s): return (1-r**(-sum(s)))/C
    A_ub=[];b_ub=[]
    for s,w in tr.items():
        row=np.zeros(K); c=0.0
        for t,c0,c1 in w:
            wt=c0+c1*r; c+=wt*(h0(t)-h0(s)); row+=wt*(g(t)-g(s))
        A_ub.append(row); b_ub.append(-c)
    A_eq=[g(full), g((0,0,0,0))]; b_eq=[1-h0(full), 0.0]
    # symmetry (i,j,a,b)->(j,i,b,a): phi_ab(k)=phi_ba(k), chi_ab(k)=-chi_ba(k), om_ab=om_ba
    for (a,b) in ((0,1),(0,0),(1,1)):
        for k in range(2*n+1):
            for name,sg in (('phi',1),('chi',-1),('om',1)):
                if (name=='chi' and not use_chi) or (name=='om' and not use_om): continue
                if (a,b)==(0,1):
                    row=np.zeros(K); row[idx[(name,0,1,k)]]=1; row[idx[(name,1,0,k)]]=-sg; A_eq.append(row); b_eq.append(0)
                elif name=='chi':
                    row=np.zeros(K); row[idx[(name,a,b,k)]]=1; A_eq.append(row); b_eq.append(0)
    starts={(1,0,0,0):n/N,(0,1,0,0):n/N,(0,0,1,0):1/N,(0,0,0,1):1/N}
    cobj=sum(wg*g(s) for s,wg in starts.items()); c0=sum(wg*h0(s) for s,wg in starts.items())
    # scale rows for conditioning
    A_ub=np.array(A_ub); b_ub=np.array(b_ub); sc=np.abs(A_ub).max(axis=1)+1e-300
    res=linprog(cobj,A_ub=A_ub/sc[:,None],b_ub=b_ub/sc,A_eq=np.array(A_eq),b_eq=np.array(b_eq),
                bounds=[(None,None)]*K,method="highs")
    phi0=(1-1/r)/(1-r**(-N))
    if res.status!=0: return None, res.message
    return c0+res.fun-phi0, res

if __name__=="__main__":
    for n in (3,5,8,12,16):
        line=[]
        for r in (1.05,1.5,2.0,5.0,30.0):
            d,_=run(n,r)
            line.append("infeas" if d is None else f"{d:+.2e}")
        print(f"n={n:<3}", "  ".join(line), flush=True)
