import pickle, sympy as sp, numpy as np, sys
from scipy.optimize import linprog
from unif import Z, sub, e, bern_coeffs_box
from cert2 import OBJ, FIXC, n, r
rv,K,e0,cons=pickle.load(open(sys.argv[1],'rb')); rv=sp.Rational(rv); e0=sp.Rational(e0)
cons=[sp.sympify(c) for c in cons]
def lin(expr):
    expr=sp.expand(expr); return [float(expr.coeff(z)) for z in Z], float(expr.subs({z:0 for z in Z}))
rows=[];rhs=[]
for c in cons:
    a,b=lin(c); nrm=max(sum(abs(t) for t in a),1e-30); rows.append([-t/nrm for t in a]+[1.0]); rhs.append(b/nrm)
# fix: P11(1,1) = FIXC(theta) >= 0 on e in [0,e0]
fx=sp.expand(FIXC.subs(sub))     # polynomial in e (theta has e factor)
fx=sp.expand(fx/e)
for b in bern_coeffs_box(fx,[e],[sp.Poly(fx,e).degree()],[(0,e0)]):
    a,c0=lin(b); rows.append([-t for t in a]+[0.0]); rhs.append(c0)
# bound: OBJ (has 1/r factor) with n=1/e
ob=sp.expand(OBJ.subs(sub).subs(r,rv).subs(n,1/e))
Pb=sp.Poly(ob,e); print('bound poly e-powers',sorted(set(m[0] for m in Pb.monoms())))
# require coefficient of e^1 == 0 and ob/e^2 <= -delta on [0,e0]
c1=sp.expand(Pb.coeff_monomial(e))
rest=sp.expand((ob-c1*e)/e**2)
Aeq=[lin(c1)[0]+[0.0]]; beq=[-lin(c1)[1]]
for b in bern_coeffs_box(rest,[e],[sp.Poly(rest,e).degree()],[(0,e0)]):
    a,c0=lin(b); rows.append(a+[0.0]); rhs.append(-c0-1e-6)
res=linprog([0.0]*len(Z)+[-1.0],A_ub=np.array(rows),b_ub=np.array(rhs),A_eq=np.array(Aeq),b_eq=np.array(beq),
            bounds=[(None,None)]*len(Z)+[(0,1)],method='highs')
print('status',res.status,res.message[:50],'slack',res.x[-1] if res.status==0 else None)
if res.status==0:
    np.save(sys.argv[1]+'.sol.npy',res.x)
    # minimal bound achievable
    rows2=[rw[:-1]+[0.0] for rw in rows]
