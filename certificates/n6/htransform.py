"""Doob h-transform with h = r^{-m}.  Y: Bd with mutant fitness 1, resident fitness r.
Check Q(S) = h(S) E^Y_S[(1 - exp(-kappa A))/kappa],  A = ∫ D(Y) dt, via Feynman-Kac linear systems:
   u(S) := E^Y_S[exp(-kappa A_tau)] solves (L^Y - kappa D) u = 0, u = 1 at absorbing.
Also report E^Y[A] (Jensen sufficient condition) and E^Y[exp(-kappa A)]."""
import numpy as np, scipy.sparse as sps, scipy.sparse.linalg as spl
from certify import lumped_system
def build(n, r, mut_fit, res_fit):
    """Lumped chain matrix pieces for a Bd process with given fitnesses (real-time rates)."""
    from chain import transitions
    tr = transitions(n); s2=2*n*(n+1)
    # transitions() weights: c0 = resident-birth part, c1 = mutant-birth part (coefficient of r)
    return tr, s2
def solve(n, r):
    from chain import transitions
    tr=transitions(n); s2=2*n*(n+1); full=(n,n,1,1)
    canon=lambda s: min(s,(s[1],s[0],s[3],s[2]))
    reps=sorted({canon(s) for s in tr}); idx={s:k for k,s in enumerate(reps)}; T=len(reps)
    kap=(n-1)*(r-1)/(2*n*(n+1))
    def mat(mut, res, shift):
        I=[];J=[];V=[]; rhs_full=np.zeros(T); rhs_empty=np.zeros(T); diag=np.zeros(T)
        for s in reps:
            k=idx[s]; out=0
            for t,c0,c1 in tr[s]:
                w=(c0*res + c1*mut)/s2; out+=w
                if t==full: rhs_full[k]+=w
                elif t==(0,0,0,0): rhs_empty[k]+=w
                else: I.append(k); J.append(idx[canon(t)]); V.append(-w)
            diag[k]=out
        D=np.array([(n*s[2]-s[0])+(n*s[3]-s[1]) for s in reps],float)
        A=sps.csr_matrix((V,(I,J)),shape=(T,T))+sps.diags(diag+shift*D)
        return A.tocsc(), rhs_full, rhs_empty, D
    # original Q via Poisson: (-L) F = D h
    A0,_,_,D=mat(r,1.0,0.0)
    h=np.array([r**(-sum(s)) for s in reps])
    F=spl.spsolve(A0, D*h)
    # Y process: mutant fitness 1, resident fitness r
    AY,rf,re,_=mat(1.0,r,0.0)
    EA=spl.spsolve(AY, D)                         # E^Y[A]
    AYk,rf,re,_=mat(1.0,r,kap)                    # (-L^Y + kappa D) u = boundary inflow (u=1 at absorbing)
    u=spl.spsolve(AYk, rf+re)
    s1,sh=idx[(0,1,0,0)],idx[(0,0,0,1)]
    avg=lambda x: (n*x[s1]+x[sh])/(n+1)
    Q=avg(F); pred=avg(h*(1-u)/kap)
    return Q, pred, avg(EA), avg(u)
for n,r in ((3,1.5),(3,3.0),(6,2.0),(10,1.2),(10,5.0),(20,2.0)):
    Q,pred,EA,Eu=solve(n,r)
    print(f"n={n:<3} r={r}: Q={Q:+.6e}  h-transform formula={pred:+.6e}  | E^Y[A]={EA:+.4f}  E^Y[exp(-kA)]={Eu:.10f}")
