"""Uniform-in-n certificate on an r-interval [ra, ra+h] for n >= n0 = 1/e0.
theta_s = sum_{k=1..3} e^k (z_k,s + u z'_k,s), u=r-ra in [0,h]; forced: e-coefficient of b0 = 1/(2r-1), of a1 = -1/(2r-1)."""
import sympy as sp, numpy as np, sys, itertools, pickle, time
from math import comb
from fractions import Fraction as F
from cert2 import RES, names, n, r, x, y, CONF, OBJ, FIXC
from unif import bern_coeffs_box
from exactlp import solve_exact
e,u,xi=sp.symbols('e u xi')
KORD=3
B0,A1=sp.Symbol('b0'),sp.Symbol('a1')
unk=[]; th={}
for s in names:
    expr=0
    for k in range(1,KORD+1):
        if k==1 and s in (B0,A1):
            expr+= e*(1 if s==B0 else -1)/(2*r-1)
        else:
            z0=sp.Symbol(f'z{k}_{s}'); z1=sp.Symbol(f'w{k}_{s}'); unk+=[z0,z1]
            expr+= e**k*(z0+u*z1)
    th[s]=expr
def toF(v): v=sp.Rational(v); return F(int(v.p),int(v.q))
def lin(expr):
    expr=sp.expand(expr); return [toF(expr.coeff(z)) for z in unk], toF(expr.subs({z:0 for z in unk}))
def strip_e(pe,idx):
    P=sp.Poly(pe,*idx); mp=min(m[-1] for m in P.monoms()); return sp.expand(pe/idx[-1]**mp)
def build(ra,h,K,e0):
    t0=time.time(); V=[];c=[]
    for hh in CONF:
        R=RES[hh].subs(th).subs(r,ra+u).subs(n,1/e)
        R=sp.expand(sp.together(sp.expand(R*e**2))*1)
        R=sp.expand(sp.cancel(R*(2*(ra+u)-1)))
        # inner lattice
        for i in range(K):
            for j in range(K):
                if hh==(0,0) and (i,j)==(0,0): continue
                if hh==(1,1) and False: pass
                pe=sp.expand(R.subs({x:i*e,y:j*e}))
                if pe==0: continue
                P=sp.Poly(pe,u,e); mp=min(m[1] for m in P.monoms()); pe=sp.expand(pe/e**mp); P=sp.Poly(pe,u,e)
                for b in bern_coeffs_box(pe,[u,e],[P.degree(u),P.degree(e)],[(0,h),(0,e0)]):
                    a,b0=lin(b); V.append(a); c.append(b0)
        boxes=['x','y'] if hh==(1,0) else ['x']
        for wb in boxes:
            pe=sp.expand(R.subs(x if wb=='x' else y, K*e+(1-K*e)*xi))
            vars_=[xi,y,u,e] if wb=='x' else [x,xi,u,e]
            P=sp.Poly(pe,*vars_); mp=min(m[3] for m in P.monoms()); pe=sp.expand(pe/e**mp); P=sp.Poly(pe,*vars_)
            for b in bern_coeffs_box(pe,vars_,[P.degree(v) for v in vars_],[(0,1),(0,1),(0,h),(0,e0)]):
                a,b0=lin(b); V.append(a); c.append(b0)
    fx=sp.expand(sp.cancel(sp.expand(FIXC.subs(th).subs(r,ra+u))/e*(2*(ra+u)-1)))
    P=sp.Poly(fx,u,e)
    for b in bern_coeffs_box(fx,[u,e],[P.degree(u),P.degree(e)],[(0,h),(0,e0)]):
        a,b0=lin(b); V.append(a); c.append(b0)
    ob=sp.expand(sp.cancel(OBJ.subs(th).subs(r,ra+u).subs(n,1/e)*(ra+u)*(2*(ra+u)-1)))
    Pb=sp.Poly(ob,e); c1=sp.expand(Pb.coeff_monomial(e)); rest=sp.expand((ob-c1*e)/e**2)
    E=[];D=[]
    for mon,cf in sp.Poly(c1,u).terms():
        a,b0=lin(cf)
        if any(t!=0 for t in a): E.append(a); D.append(b0)
        else: assert b0==0
    P=sp.Poly(rest,u,e)
    for b in bern_coeffs_box(rest,[u,e],[P.degree(u),P.degree(e)],[(0,h),(0,e0)]):
        a,b0=lin(b); V.append([-t for t in a]); c.append(-b0-F(1,10**7))
    return V,c,E,D,time.time()-t0
if __name__=="__main__":
    ra=sp.Rational(sys.argv[1]); h=sp.Rational(sys.argv[2]); K=int(sys.argv[3]); n0=int(sys.argv[4])
    V,c,E,D,tb=build(ra,h,K,sp.Rational(1,n0))
    z,info=solve_exact(V,c,E,D,len(unk))
    print(f'r in [{ra},{ra+h}], n>={n0}, K={K}: {info}  ({len(V)} constraints, build {tb:.0f}s)',flush=True)
    if z: pickle.dump((str(ra),str(h),K,n0,[str(s) for s in unk],z),open(f'ucert_{float(ra):.4f}_{float(ra+h):.4f}_{n0}.pkl','wb'))
