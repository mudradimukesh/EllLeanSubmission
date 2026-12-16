"""Fast exact builder for uniform-in-n certificates on boxes (dict polynomials, Fraction arithmetic)."""
import sympy as sp, numpy as np, itertools, pickle, time, sys
from fractions import Fraction as F
from math import comb
from cert2 import RES, names, n, r, x, y, CONF, OBJ, FIXC
NAMES=[str(s) for s in names]
# ---------- dict polynomials in variables V=(x,y,u,e) ----------
def padd(p,q,c=1):
    out=dict(p)
    for k,v in q.items():
        out[k]=out.get(k,0)+c*v
        if out[k]==0: del out[k]
    return out
def pmul(p,q):
    out={}
    for k1,v1 in p.items():
        for k2,v2 in q.items():
            k=tuple(a+b for a,b in zip(k1,k2)); out[k]=out.get(k,0)+v1*v2
    return {k:v for k,v in out.items() if v!=0}
def ppow(p,m):
    out={(0,0,0,0):F(1)}
    for _ in range(m): out=pmul(out,p)
    return out
X={(1,0,0,0):F(1)}; Y={(0,1,0,0):F(1)}; U={(0,0,1,0):F(1)}; E={(0,0,0,1):F(1)}; ONE={(0,0,0,0):F(1)}
def const(c): return {(0,0,0,0):F(c)} if c!=0 else {}
def toF(v): v=sp.Rational(v); return F(int(v.p),int(v.q))
# ---------- basis residuals from sympy (once) ----------
_cache={}
def basis():
    if 'b' in _cache: return _cache['b']
    out={}
    for h in CONF:
        R=sp.expand(RES[h]); terms={}
        terms['const']=sp.Poly(R.subs({s:0 for s in names}),x,y,n,r)
        for s in names: terms[str(s)]=sp.Poly(R.coeff(s),x,y,n,r)
        out[h]=terms
    terms={}
    for nm,Ex in (('fix',FIXC),('obj',OBJ*r*n)):
        Ex=sp.expand(Ex); terms[nm]={str(s):sp.Poly(Ex.coeff(s),x,y,n,r) for s in names}
    out['aux']=terms
    _cache['b']=out; return out
def convert(P,ra,shift_e):
    """sympy Poly in x,y,n,r -> dict poly in x,y,u,e with n=1/e, r=ra+u, multiplied by e^shift_e."""
    rpoly={(0,0,0,0):F(ra),(0,0,1,0):F(1)}; rp=[ONE]
    out={}
    for (a,b,c,d),cf in P.terms():
        while len(rp)<=d: rp.append(pmul(rp[-1],rpoly))
        term=pmul({(a,b,0,shift_e-c):toF(cf)},rp[d])
        out=padd(out,term)
    assert all(k[3]>=0 for k in out), 'negative e power'
    return out
def subst_xy(p,xs,ys):
    """substitute x->xs, y->ys (dict polys)."""
    out={}; xp=[ONE]; yp=[ONE]
    for (a,b,c,d),v in p.items():
        while len(xp)<=a: xp.append(pmul(xp[-1],xs))
        while len(yp)<=b: yp.append(pmul(yp[-1],ys))
        out=padd(out,pmul(pmul(xp[a],yp[b]),{(0,0,c,d):v}))
    return out
def bernstein(polys,ranges,dims):
    """polys: list of dict polys sharing variables; ranges: per var (lo,hi) for active dims (indices into 4-tuple).
    returns array (len(polys), ncoef) of Fractions."""
    degs=[max([max([k[dm] for k in p] or [0]) for p in polys] or [0]) for dm in dims]
    mats=[]
    for d,(lo,hi) in zip(degs,ranges):
        # power basis in v -> in t (v = lo+(hi-lo)t) -> Bernstein
        assert lo==0
        M=np.empty((d+1,d+1),dtype=object)
        for k in range(d+1):
            for m in range(d+1):
                M[k,m]=F(comb(k,m),comb(d,m))*F(hi)**m if m<=k else F(0)
        mats.append(M)
    out=[]
    for p in polys:
        C=np.zeros([d+1 for d in degs],dtype=object)
        for kk,v in p.items():
            C[tuple(kk[dm] for dm in dims)]+=v
        for ax,M in enumerate(mats):
            C=np.tensordot(M,C,axes=([1],[ax])); C=np.moveaxis(C,0,ax)
        out.append(C.reshape(-1))
    return np.array(out,dtype=object)
