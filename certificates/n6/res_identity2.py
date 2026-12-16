"""Identity check RES*n^2 == chain-based residual, exact rationals via lambdified polynomial coefficient arrays."""
import sympy as sp
from fractions import Fraction as F
from cert2 import RES, names, n, r, x, y, CONF
from fullr2 import build, NV
import chain
ii,jj=sp.symbols('ii jj')
funcs={}
for h in CONF:
    R=sp.expand(RES[h]*n**2)
    R=sp.expand(R.subs({x:ii/n,y:jj/n}))
    for k,s in enumerate(names):
        funcs[(h,k)]=sp.Poly(sp.expand(R.coeff(s)),ii,jj,n,r)
    funcs[(h,-1)]=sp.Poly(sp.expand(R.subs({s:0 for s in names})),ii,jj,n,r)
def ev(P,i,j,nv,rv):
    return sum(F(int(sp.fraction(c)[0]),int(sp.fraction(c)[1]))*F(i)**a*F(j)**b*F(nv)**cc*rv**d for (a,b,cc,d),c in P.terms())
maxdeg=max(max(sum(m) for m in P.monoms()) for P in funcs.values()); print('max total degree',maxdeg)
ok=True
for nv in range(4,16):
    A,B,a0,obj,fix=build(nv); T=chain.transitions(nv); states=list(T.keys())
    for rv in (F(3,2),F(7,3)):
        for k,s_ in enumerate(states):
            i,j,a,b=s_
            if (a,b)==(0,1): continue
            for basis in range(-1,NV):
                val=ev(funcs[((a,b),basis)],i,j,nv,rv)
                ref=(int(A[k][basis])+rv*int(B[k][basis])) if basis>=0 else F(int(a0[k]))
                if val!=ref: ok=False; print('MISMATCH',nv,rv,basis,s_,val,ref)
    print('n=',nv,'ok so far',ok,flush=True)
print('IDENTITY',ok)
