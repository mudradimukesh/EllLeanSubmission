"""Certificate psi = r^{-m} P_ab(x,y), x=i/n, y=j/n, P quadratic, symmetric (P01(x,y)=P10(y,x)).
Conditions: residual R_ab(x,y) = (-L psi)/r^{-m} - D >= 0 on [0,1]^2 (Bernstein, tensor degree K),
P00(0,0)=0, P11(1,1)>=0.  Then N*Q_unif <= (1/r)[ n(P00(1/n,0)+P00(0,1/n)) + P10(0,0)+P01(0,0) ] =: B.
"""
import sympy as sp, numpy as np
from math import comb
from scipy.optimize import linprog
n,r,x,y=sp.symbols('n r x y',positive=True)
mons=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
T={}
names=[]
def sym(nm):
    s=sp.Symbol(nm); names.append(s); return s
# P00 symmetric: c0 + c1(x+y) + c2(x^2+y^2) + c3 xy ; c0 = 0 imposed
a1,a2,a3=sym('a1'),sym('a2'),sym('a3')
b0,b1,b2,b3,b4,b5=[sym(f'b{k}') for k in range(6)]
c0,c1,c2,c3=[sym(f'c{k}') for k in range(4)]
def P(a,b,X,Y):
    if (a,b)==(0,0): return a1*(X+Y)+a2*(X**2+Y**2)+a3*X*Y
    if (a,b)==(1,0): return b0+b1*X+b2*Y+b3*X**2+b4*X*Y+b5*Y**2
    if (a,b)==(0,1): return b0+b1*Y+b2*X+b3*Y**2+b4*X*Y+b5*X**2
    return c0+c1*(X+Y)+c2*(X**2+Y**2)+c3*X*Y
S=n+1; H=2*n
def residual(a,b):
    i=n*x; j=n*y; h=1/n
    Ps=P(a,b,x,y); R=0
    ups=[((x+h,y,a,b), i*S*(n-i)+j*S*(n-i)+a*H*(n-i)),((x,y+h,a,b), i*S*(n-j)+j*S*(n-j)+b*H*(n-j))]
    if a==0: ups.append(((x,y,1,b), i*S+b*H))
    if b==0: ups.append(((x,y,a,1), j*S+a*H))
    downs=[((x-h,y,a,b),(n-i)*S*i+(n-j)*S*i+(1-a)*H*i),((x,y-h,a,b),(n-i)*S*j+(n-j)*S*j+(1-b)*H*j)]
    if a==1: downs.append(((x,y,0,b),(n-i)*S+(1-b)*H))
    if b==1: downs.append(((x,y,a,0),(n-j)*S+(1-a)*H))
    for (X,Y,aa,bb),w in ups: R+=w*(r*Ps-P(aa,bb,X,Y))
    for (X,Y,aa,bb),w in downs: R+=w*(Ps-r*P(aa,bb,X,Y))
    D=(n*a-i)+(n*b-j)
    return sp.expand(R-D)
CONF=[(0,0),(1,0),(1,1)]
RES={h:residual(*h) for h in CONF}
def bern_exprs(K):
    out=[]
    for h in CONF:
        p=sp.Poly(RES[h],x,y)
        co={m:c for m,c in p.terms()}
        for k in range(K+1):
            for l in range(K+1):
                e=sum(c*sp.Rational(comb(k,u)*comb(l,v),comb(K,u)*comb(K,v)) for (u,v),c in co.items() if u<=k and v<=l)
                out.append(((h,k,l),sp.expand(e)))
    return out
OBJ=sp.expand((n*(P(0,0,1/n,0)+P(0,0,0,1/n))+P(1,0,0,0)+P(0,1,0,0))/r)
FIXC=sp.expand(P(1,1,1,1))
_cache={}
def numeric(K):
    if K in _cache: return _cache[K]
    ex=bern_exprs(K)
    lin=[]
    for key,e in ex:
        coefs=[sp.lambdify((n,r),e.coeff(s)) for s in names]
        const=sp.lambdify((n,r),e.subs({s:0 for s in names}))
        lin.append((key,coefs,const))
    obj=[sp.lambdify((n,r),OBJ.coeff(s)) for s in names]
    fixc=[sp.lambdify((n,r),FIXC.coeff(s)) for s in names]
    _cache[K]=(lin,obj,fixc); return _cache[K]
def solve(nv,rv,K=4):
    lin,obj,fixc=numeric(K)
    A=[];b=[];keys=[]
    for key,coefs,const in lin:
        A.append([-float(f(nv,rv)) for f in coefs]); b.append(float(const(nv,rv))); keys.append(key)
    A.append([-float(f(nv,rv)) for f in fixc]); b.append(0.0); keys.append('fix')
    c=[float(f(nv,rv)) for f in obj]
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*len(c),method='highs')
    tight=[keys[k] for k in range(len(keys)) if res.status==0 and abs(res.slack[k])<1e-9*max(1,abs(b[k]))]
    return res,tight
if __name__=="__main__":
    from qgrid import q
    for nv in [20,40,80]:
        for rv in [1+0.5/(2*nv+2),1.1,1.5,2,5,10,100]:
            res,tight=solve(nv,rv)
            qc,qh=q(nv,rv) if nv<=60 else (float('nan'),float('nan'))
            print(nv,round(rv,4),res.status,res.fun,'true',(2*nv*qc+2*qh)*2*nv*(nv+1) if nv<=60 else None, 'ntight',len(tight),flush=True)
