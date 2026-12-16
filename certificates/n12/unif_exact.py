import pickle, sympy as sp, sys
from fractions import Fraction as F
from unif import Z, sub, e, bern_coeffs_box, FORCED, set_forced
from cert2 import OBJ, FIXC, n, r
from exactlp import solve_exact
def toF(x): x=sp.Rational(x); return F(int(x.p),int(x.q))
def lin(expr):
    expr=sp.expand(expr); return [toF(expr.coeff(z)) for z in Z], toF(expr.subs({z:0 for z in Z}))
def run(fname,delta=F(1,10**6)):
    rv,K,e0,cons=pickle.load(open(fname,'rb')); rv=sp.Rational(rv); e0=sp.Rational(e0); set_forced(rv)
    V=[];c=[]
    for cc in cons:
        a,b=lin(sp.sympify(cc)); V.append(a); c.append(b)
    fx=sp.expand(sp.expand(FIXC.subs(sub).subs(FORCED))/e)
    for b in bern_coeffs_box(fx,[e],[sp.Poly(fx,e).degree()],[(0,e0)]):
        a,b0=lin(b); V.append(a); c.append(b0)
    ob=sp.expand(OBJ.subs(sub).subs(FORCED).subs(r,rv).subs(n,1/e)); Pb=sp.Poly(ob,e)
    c1=sp.expand(Pb.coeff_monomial(e)); rest=sp.expand((ob-c1*e)/e**2)
    for b in bern_coeffs_box(rest,[e],[sp.Poly(rest,e).degree()],[(0,e0)]):
        a,b0=lin(b); V.append([-t for t in a]); c.append(-b0-delta)
    a1,b1=lin(c1)
    E=[a1] if any(t!=0 for t in a1) else []; D_=[b1] if E else []
    if not E: assert b1==0, ('leading bound term nonzero',b1)
    z,info=solve_exact(V,c,E,D_,len(Z))
    return z,info
if __name__=="__main__":
    z,info=run(sys.argv[1]); print(info)
    if z: pickle.dump(z,open(sys.argv[1]+'.exact.pkl','wb'))
