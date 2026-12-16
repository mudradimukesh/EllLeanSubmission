"""LP search for a positivity certificate:
   psi_S(r) = sum_{k=kmin}^{kmax} psi_{S,k} r^k  on transient lumped states (psi = 0 at absorbing),
   E_S(r) := Ls psi(S) - 2n(n+1) D_S r^{-m_S}  must equal (r-1) * (nonneg-coefficient Laurent poly)
            <=> sum_k e_{S,k} = 0  and  every partial sum  sum_{l<=k} e_{S,l} <= 0,
   start average psi0(r) = (n psi(0,1,0,0) + psi(0,0,0,1))/(n+1) likewise (r-1)*(nonneg)."""
import numpy as np, sys
from scipy.optimize import linprog
from certify import lumped_system
def run(n, kmin, kmax, verbose=True):
    reps, rows, levels, cvec = lumped_system(n)
    idx={s:k for k,s in enumerate(reps)}; T=len(reps); K=kmax-kmin+1
    var=lambda s,k: idx[s]*K + (k-kmin)
    nv=T*K
    elo, ehi = kmin, kmax+1          # degree range of E_S
    lo = min(elo, -(2*n+2))
    A_ub=[]; b_ub=[]; A_eq=[]; b_eq=[]
    for s in reps:
        offs, _ = rows[s]
        # E_S coefficients as affine functions of psi: dict degree -> (row vector, const)
        coef={}
        def add(deg, v=None, const=0.0):
            if deg not in coef: coef[deg]=[np.zeros(nv),0.0]
            if v is not None: coef[deg][0]+=v
            coef[deg][1]+=const
        # Ls psi(S) = - sum_t M_{S,t} psi_t   (M = diag(total) - offdiag); offs stores M entries (c0 + c1 r)
        for t,(a0,a1) in offs.items():
            for k in range(kmin,kmax+1):
                v=np.zeros(nv); v[var(t,k)]=-a0; add(k,v)
                v=np.zeros(nv); v[var(t,k)]=-a1; add(k+1,v)
        i,j,a,b=s; D=(n*a-i)+(n*b-j); m=sum(s)
        add(-m, None, -2*n*(n+1)*D)
        degs=sorted(coef)
        # partial sums <= 0 ; total = 0
        run_v=np.zeros(nv); run_c=0.0
        for dgr in range(min(degs), max(degs)+1):
            if dgr in coef: run_v=run_v+coef[dgr][0]; run_c+=coef[dgr][1]
            if dgr<max(degs):
                A_ub.append(run_v.copy()); b_ub.append(-run_c)
        A_eq.append(run_v.copy()); b_eq.append(-run_c)
    # start average condition
    s1=(0,1,0,0); sh=(0,0,0,1)
    run_v=np.zeros(nv)
    for k in range(kmin,kmax+1):
        run_v[var(s1,k)]+=n/(n+1); run_v[var(sh,k)]+=1/(n+1)
        if k<kmax: A_ub.append(run_v.copy()); b_ub.append(0.0)
    A_eq.append(run_v.copy()); b_eq.append(0.0)
    A_ub=np.array(A_ub); b_ub=np.array(b_ub)
    sc=np.abs(A_ub).max(axis=1)+1e-300
    res=linprog(np.zeros(nv), A_ub=A_ub/sc[:,None], b_ub=b_ub/sc, A_eq=np.array(A_eq), b_eq=np.array(b_eq),
                bounds=[(None,None)]*nv, method="highs")
    if verbose: print(f"n={n} (N={2*n+2}), psi degrees [{kmin},{kmax}], vars {nv}: {res.message[:60]}")
    return res, reps, K
if __name__=="__main__":
    for n in (2,3):
        N=2*n+2
        for kmax in (0,1,2,3):
            run(n, -N, kmax)
