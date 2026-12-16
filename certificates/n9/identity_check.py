"""Check exact identities numerically on the lumped chain.
(1) D = -2n L(a+b) + t W   (pointwise, real-time generator)
(2) Q = E_unif ∫ D r^{-m}  vs  boundary + t E_unif ∫ r^{-m} Lambda,  Lambda = W - (n-1)/(n+1)(a+b)D - 2n H
"""
import numpy as np, scipy.sparse as sps, scipy.sparse.linalg as spl
from chain import transitions
def check(n, r):
    t = r - 1; tr = transitions(n); s2 = 2*n*(n+1)
    def realrate(c0,c1): return (c0 + c1*r)/s2
    worst = 0
    for s, lst in tr.items():
        i,j,a,b = s
        Lg = sum(realrate(c0,c1)*((t_[2]+t_[3]) - (a+b)) for t_,c0,c1 in lst)
        D = (n*a-i)+(n*b-j)
        W = (1-a)*i + (1-b)*j + (2*n/(n+1))*(a*(1-b)+b*(1-a))
        worst = max(worst, abs(D - (-2*n*Lg + t*W)))
    return worst
for n,r in ((3,1.7),(6,2.5),(10,1.2)):
    print(f"identity (1): n={n} r={r}: max |D - (-2nL(a+b) + tW)| = {check(n,r):.2e}")

from certify import lumped_system
def decomposition(n, r):
    t = r-1; tr = transitions(n); s2 = 2*n*(n+1); N = 2*n+2
    f = lambda s: r**(-sum(s))
    psi = lambda s: -2*n*(s[2]+s[3])*f(s)
    full=(n,n,1,1)
    def val(s, fn):
        if s==(0,0,0,0): return 0.0
        return fn(s)
    left = {}; lam_formula_err = 0; maxleft = -1e9
    for s,lst in tr.items():
        i,j,a,b = s
        Lpsi = sum((c0+c1*r)/s2*(val(t_,psi) - psi(s)) for t_,c0,c1 in lst)
        D = (n*a-i)+(n*b-j)
        lf = D*f(s) - Lpsi
        left[s] = lf
        # formula
        W = (1-a)*i + (1-b)*j + (2*n/(n+1))*(a*(1-b)+b*(1-a))
        H = (1-a)*r*(i/(2*n)+b/(n+1)) + a*((n-i)/(2*n)+(1-b)/(n+1)) + (1-b)*r*(j/(2*n)+a/(n+1)) + b*((n-j)/(2*n)+(1-a)/(n+1))
        Lam = W - (n-1)/(n+1)*(a+b)*D - 2*n*H
        lam_formula_err = max(lam_formula_err, abs(lf - t*f(s)*Lam))
        maxleft = max(maxleft, lf/f(s))
    # occupation integrals on the lumped chain
    reps, rows, levels, cvec = lumped_system(n)
    idx={s:k for k,s in enumerate(reps)}; T=len(reps)
    I=[];J=[];V=[]
    for s in reps:
        offs,_=rows[s]
        for t_,(a0,a1) in offs.items(): I.append(idx[s]); J.append(idx[t_]); V.append(a0+a1*r)
    M=sps.csr_matrix((V,(I,J)),shape=(T,T)).tocsc()
    def Eint(phi):
        x=spl.spsolve(M, np.array([s2*phi(s) for s in reps]))
        return (n*x[idx[(0,1,0,0)]] + x[idx[(0,0,0,1)]])/(n+1)
    Q = Eint(lambda s: ((n*s[2]-s[0])+(n*s[3]-s[1]))*f(s))
    Lint = Eint(lambda s: left[s] if s in left else left[(s[1],s[0],s[3],s[2])])
    # fixation probability Phi_l
    xb = spl.spsolve(M, np.array([rows[s][1][0]+rows[s][1][1]*r for s in reps]))
    Phil = (n*xb[idx[(0,1,0,0)]] + xb[idx[(0,0,0,1)]])/(n+1)
    B = 2*n/(r*(n+1)) - 4*n*r**(-N)*Phil
    print(f"n={n} r={r}: leftover-formula err {lam_formula_err:.1e}; max leftover/r^-m = {maxleft:+.3e} (should be <= 0)")
    print(f"      Q = {Q:+.6e};  B + E∫leftover = {B+Lint:+.6e};  B = {B:+.4f}, E∫leftover = {Lint:+.4f}")
for n,r in ((3,1.7),(6,2.5),(10,1.2),(20,2.0)):
    decomposition(n,r)
