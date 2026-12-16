"""Uniform-in-n certificate at fixed r (prototype).
theta = e*phi + e^2*chi + e^3*omega  (e=1/n), each a 13-vector.  Residual polynomial (times n^2 scaling) in x,y,e.
Domains: inner lattice points (i,j) with i,j<K (polys in e on [0,e0]); outer boxes {x>=K e} and {y>=K e}.
Positivity via Bernstein coefficients (LP)."""
import sympy as sp, numpy as np, sys, itertools
from math import comb
from scipy.optimize import linprog
import scipy.sparse as sps
from cert2 import RES, names, n, r, x, y, CONF, OBJ, FIXC
e=sp.Symbol('e'); xi=sp.Symbol('xi')
KORD=3
coef={}
for k in range(1,KORD+1):
    for s in names: coef[(k,s)]=sp.Symbol(f'z{k}_{s}')
Z=list(coef.values())
sub={s:sum(coef[(k,s)]*e**k for k in range(1,KORD+1)) for s in names}
FORCED={}
def set_forced(rv):
    FORCED.clear(); FORCED[coef[(1,sp.Symbol('b0'))]]=1/(2*rv-1); FORCED[coef[(1,sp.Symbol('a1'))]]=-1/(2*rv-1)
def resid_e(h,rv):
    R=RES[h].subs(sub).subs(FORCED).subs(r,rv).subs(n,1/e)
    R=sp.expand(R*e**2)          # n^2 * R  -> should be polynomial in e?
    return R
def bern_coeffs_box(poly,vars_,degs,ranges):
    """Bernstein coefficients of polynomial (linear in Z) over box; returns list of linear exprs."""
    P=sp.Poly(poly,*vars_)
    # affine map each var to [0,1]
    t=sp.symbols('t0:%d'%len(vars_))
    expr=P.as_expr().subs({v:lo+(hi-lo)*ti for v,ti,(lo,hi) in zip(vars_,t,ranges)},simultaneous=True)
    Q=sp.Poly(sp.expand(expr),*t)
    terms=Q.terms()
    out=[]
    for idx in itertools.product(*[range(d+1) for d in degs]):
        val=0
        for mon,c in terms:
            if all(m<=k for m,k in zip(mon,idx)):
                w=1
                for m,k,d in zip(mon,idx,degs): w*=sp.Rational(comb(k,m),comb(d,m))
                val+=w*c
        out.append(sp.expand(val))
    return out
if __name__=="__main__":
    rv=sp.Rational(sys.argv[1]) if len(sys.argv)>1 else sp.Integer(2)
    K=int(sys.argv[2]) if len(sys.argv)>2 else 4
    e0=sp.Rational(1,int(sys.argv[3]) if len(sys.argv)>3 else 30)
    set_forced(rv)
    cons=[]
    for h in CONF:
        R=resid_e(h,rv)
        P=sp.Poly(R,x,y,e); print(h,'degrees x,y,e:',P.degree(x),P.degree(y),P.degree(e),'min e power', min(m[2] for m in P.monoms()),flush=True)
        de=P.degree(e)
        # inner lattice points
        for i in range(K):
            for j in range(K):
                if h==(0,0) and (i,j)==(0,0): continue
                pe=sp.expand(R.subs({x:i*e,y:j*e}))
                if pe==0: continue
                Pp=sp.Poly(pe,e); mp=min(m[0] for m in Pp.monoms())
                pe=sp.expand(pe/e**mp)
                d=sp.Poly(pe,e).degree()
                cons+=bern_coeffs_box(pe,[e],[max(d,0)],[(0,e0)])
        # outer boxes: x in [K e,1] (xi param), y in [0,1]; and y in [K e,1], x in [0,1]
        for which in ('x','y'):
            if which=='x': pe=sp.expand(R.subs(x,K*e+(1-K*e)*xi)); vars_=[xi,y,e]
            else: pe=sp.expand(R.subs(y,K*e+(1-K*e)*xi)); vars_=[x,xi,e]
            Pp=sp.Poly(pe,*vars_)
            mp=min(m[2] for m in Pp.monoms()); pe=sp.expand(pe/e**mp); Pp=sp.Poly(pe,*vars_)
            degs=[Pp.degree(v) for v in vars_]
            cons+=bern_coeffs_box(pe,vars_,degs,[(0,1),(0,1),(0,e0)])
            if h!=(1,0): break   # symmetric configs: one box suffices? (no: need both unless symmetric) 
        print(' constraints so far',len(cons),flush=True)
    print('total constraints',len(cons))
    import pickle; pickle.dump((str(rv),K,str(e0),[str(c) for c in cons]),open(f'unif_cons_{rv}_{K}.pkl','wb'))
