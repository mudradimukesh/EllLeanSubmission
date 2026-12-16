"""Spot-check a uniform certificate (theta(n) = sum_k e^k z_k with forced values) at specific n using fullr2 rows (exact)."""
import pickle, sys, sympy as sp
from fractions import Fraction as F
from fullr2 import build, exactdot, NV
from unif import Z, coef, FORCED, set_forced
from cert2 import names
def theta_at(zsol,rv,n):
    set_forced(sp.Rational(rv)); vals={str(k):v for k,v in zip(Z,zsol)}
    for k,v in FORCED.items(): vals[str(k)]=F(str(sp.Rational(v)))
    th=[]
    for s in names:
        th.append(sum(vals[str(coef[(k,s)])]*F(1,n)**k for k in (1,2,3)))
    return th
def check(fname,rv,n):
    z=pickle.load(open(fname,'rb')); th=theta_at(z,rv,n); r=F(rv)
    A,B,a0,obj,fix=build(n)
    a,L=exactdot(A,th); b,_=exactdot(B,th)
    worst=min(F(int(x),L)+r*F(int(y),L)+int(c) for x,y,c in zip(a,b,a0))
    bound=sum(int(o)*t for o,t in zip(obj,th)); fx=sum(int(f)*t for f,t in zip(fix,th))
    return worst>=0, fx>=0, bound<0, float(worst)
if __name__=="__main__":
    for n in map(int,sys.argv[3:]): print(n, check(sys.argv[1],sys.argv[2],n), flush=True)
