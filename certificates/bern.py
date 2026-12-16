import sympy as sp, numpy as np, itertools, math
from scipy.optimize import linprog
from symres import residual, th, n as N_, r as R_, i as I_, j as J_, P as Pfun
from math import comb
hubs=[(0,0),(1,0),(1,1)]   # (0,1) by symmetry
x,y=sp.symbols('x y')
# symmetry reduction: express (0,1) thetas via (1,0)
sw={(0,0):(0,0),(1,0):(0,1),(0,1):(1,0),(2,0):(0,2),(0,2):(2,0),(1,1):(1,1)}
subs={}
for mn in sw: subs[th[((0,1),mn)]]=th[((1,0),sw[mn])]
for mn in [(1,0),(2,0)]: subs[th[((0,0),sw[mn])]]=th[((0,0),mn)]; subs[th[((1,1),sw[mn])]]=th[((1,1),mn)]
free=[t for t in th.values() if t not in subs]
RES={h:sp.expand(residual(*h).subs(subs)) for h in hubs}
def lp(nv,rv,deg=3,verbose=True):
    rows=[];rhs=[]
    for h in hubs:
        R=sp.expand(RES[h].subs({N_:nv,R_:rv}).subs({I_:nv*x,J_:nv*y}))
        poly=sp.Poly(R,x,y)
        coefs={}
        for (a,c),cf in poly.terms(): coefs[(a,c)]=cf
        d1=d2=deg
        for k in range(d1+1):
            for l in range(d2+1):
                expr=0
                for (a,c),cf in coefs.items():
                    if a<=k and c<=l:
                        expr+=cf*sp.Rational(comb(k,a)*comb(l,c),comb(d1,a)*comb(d2,c))
                expr=sp.expand(expr)
                row=[float(expr.coeff(t)) for t in free]; const=float(expr.subs({t:0 for t in free}))
                rows.append([-v for v in row]); rhs.append(const)
    # objective: N*bound
    P00=lambda a,b,ii,jj: Pfun(a,b,ii,jj)
    ext=sp.expand(Pfun(0,0,0,0).subs(subs)); fix=sp.expand((Pfun(1,1,nv,nv)*sp.Rational(1)/sp.nsimplify(rv)**(2*nv+2)).subs(subs))
    rows.append([float((ext-fix).coeff(t)) for t in free]); rhs.append(0.0)
    obj=sp.expand((sp.nsimplify(nv)/sp.nsimplify(rv)*(Pfun(0,0,1,0)+Pfun(0,0,0,1))+1/sp.nsimplify(rv)*(Pfun(1,0,0,0)+Pfun(0,1,0,0))).subs(subs) - (2*nv+2)*ext)
    cvec=[float(obj.coeff(t)) for t in free]
    res=linprog(cvec,A_ub=np.array(rows),b_ub=np.array(rhs),bounds=[(None,None)]*len(free),method='highs')
    return res
if __name__=="__main__":
    from qgrid import q
    for nv in [10,20,40]:
        for rv in [1.5,2.0,5.0]:
            for deg in [3,5]:
                res=lp(nv,rv,deg); qc,qh=q(nv,rv)
                print(nv,rv,deg,res.status,res.fun,' true',2*nv*qc+2*qh,flush=True)
