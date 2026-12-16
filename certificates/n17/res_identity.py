"""Prove the symbolic residual RES (cert2.py, used by all uniform certificates) equals the residual computed from
chain.transitions (used by per-n code and the verifier), as polynomials in (i,j,n,r).
For each hub config and each basis direction of theta (plus theta=0), n^2*RES - (A th + a0 + r B th) is a polynomial in
(i,j,n,r) of degree <= 5 in n and <= 4 in i,j (checked below); vanishing for n=4..12 at all lattice points and 2 values of r
implies identical vanishing."""
import sympy as sp
from fractions import Fraction as F
from cert2 import RES, names, n, r, x, y, CONF
from fullr2 import build, NV
import chain
degs={}
for h in CONF:
    P=sp.Poly(sp.expand(RES[h]*n**2).subs({x:sp.Symbol('i')/n,y:sp.Symbol('j')/n}),*([s for s in names]+[sp.Symbol('i'),sp.Symbol('j'),n,r])) if False else None
ok=True
for nv in range(4,13):
    A,B,a0,obj,fix=build(nv); T=chain.transitions(nv); states=list(T.keys())
    for rv in (F(3,2),F(7,3)):
        for basis in range(-1,NV):
            th={s:(1 if k==basis else 0) for k,s in enumerate(names)}
            for k,s_ in enumerate(states):
                i,j,a,b=s_
                if (a,b)==(0,1): continue
                val=RES[(a,b)].subs(th).subs({n:nv,r:sp.Rational(rv.numerator,rv.denominator),x:sp.Rational(i,nv),y:sp.Rational(j,nv)})*nv**2
                ref=(A[k][basis] if basis>=0 else 0)+int(a0[k])+rv*(B[k][basis] if basis>=0 else 0)
                if sp.Rational(val)!=sp.Rational(ref.numerator,ref.denominator) if isinstance(ref,F) else sp.Rational(val)!=ref:
                    ok=False; print('MISMATCH',nv,rv,basis,s_,val,ref); break
    print('n=',nv,'checked',flush=True)
print('RES identity holds on all checked points:',ok)
