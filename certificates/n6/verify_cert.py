"""Independent exact verifier for cert_n{n}.pkl.  Proves Phi_ell(r) < Phi_0(r) for all r>1 for that n.
Logic: psi(s) = r^{-m} P_{ab}(i/n,j/n) with P00(0,0)=0 (so psi(ext)=0), psi(fix)=r^{-N}P11(1,1)>=0.
If -L psi >= D r^{-m} on all transient states then q(S) <= psi(S) for every start, and
N*Qcal <= sum_starts psi = (1/r)*sum_starts P < 0  =>  Phi_ell < Phi_0 (identity Phi_ell-Phi_0 = kappa*Qcal, kappa>0)."""
import pickle, sys, chain
PREFIX='cert_n'
from fractions import Fraction as F
# --- tiny polynomial arithmetic over Q (lists, low->high) ---
def padd(a,b):
    m=max(len(a),len(b)); return [(a[k] if k<len(a) else 0)+(b[k] if k<len(b) else 0) for k in range(m)]
def pscale(a,c): return [c*x for x in a]
def pmul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out
def bern_nonneg(p,lo,hi):
    """sufficient check p>=0 on [lo,hi] via Bernstein coefficients (exact)."""
    # substitute r = lo + (hi-lo)*u
    d=len(p)-1; q=[F(0)]
    for k in reversed(range(len(p))): q=padd(pmul(q,[lo,hi-lo]),[p[k]])
    q=q+[F(0)]*(d+1-len(q))
    from math import comb
    b=[sum(F(comb(k,i),comb(d,i))*q[i] for i in range(k+1)) for k in range(d+1)]
    return min(b)>=0
def Pfun(th,a,b,x,y):
    """ansatz (independent re-implementation): th = 14 params as polynomials in the piece variable."""
    a1,a2,a3,b0,b1,b2,b3,b4,b5,c0,c1,c2,c3=[th[k] for k in range(13)]
    if (a,b)==(0,0): return padd(padd(pscale(a1,x+y),pscale(a2,x*x+y*y)),pscale(a3,x*y))
    if (a,b)==(0,1): x,y=y,x; a,b=1,0
    if (a,b)==(1,0):
        out=b0
        for co,mon in ((b1,x),(b2,y),(b3,x*x),(b4,x*y),(b5,y*y)): out=padd(out,pscale(co,mon))
        return out
    out=c0
    for co,mon in ((c1,x+y),(c2,x*x+y*y),(c3,x*y)): out=padd(out,pscale(co,mon))
    return out
def theta1_exact(n):
    d=F(1,n+3); t=[F(0)]*13
    t[0]=-d; t[3]=d; t[4]=-d; t[5]=-d; t[9]=2*d; t[10]=-d
    return t
def check(n):
    cert=pickle.load(open(PREFIX+f'{n}.pkl','rb')); T=chain.transitions(n); N=2*n+2
    starts=[((1,0,0,0),n),((0,1,0,0),n),((0,0,1,0),1),((0,0,0,1),1)]
    covered=[]
    for kind,lo,hi,A,B in cert:
        assert isinstance(lo,F) and (hi is None or isinstance(hi,F)), 'non-exact endpoints'
        # theta as polynomial in variable v:  first: v=r, th=A+(r-1)B ; mid: th=A+(r-lo)B ; inf: v=s=1/r, th=s A1+s^2 A2+s^3 A3
        if kind in ('first','mid','anch'):
            base=F(1) if kind=='first' else lo
            if kind=='anch':
                th1=theta1_exact(n)
                # th1 + (r-1)A + (r-1)^2 B  as poly in r
                th=[[t-a+b, a-2*b, b] for t,a,b in zip(th1,A,B)]
            else:
                th=[[a-base*b,b] for a,b in zip(A,B)]   # A + (r-base)B  as poly in r
            rpoly=[F(0),F(1)]
            def P(s): i,j,a,b=s; return Pfun(th,a,b,F(i,n),F(j,n))
            for s,l in T.items():
                i,j,a,b=s; D=(n*a-i)+(n*b-j); R=[F(-D)]
                Ps=P(s)
                for t,c0,c1 in l:
                    Pt=P(t) if t not in ((0,0,0,0),(n,n,1,1)) else (P(t))
                    if c1: R=padd(R,pscale(padd(pmul(rpoly,Ps),pscale(Pt,-1)),c1))
                    if c0: R=padd(R,pscale(padd(Ps,pscale(pmul(rpoly,Pt),-1)),c0))
                if kind in ('first','anch'):
                    val1=sum(R)   # R(1)
                    assert val1==0, ('first piece: residual at r=1 nonzero',s)
                    # divide by (r-1): synthetic division
                    q=[F(0)]*(len(R)-1); rem=F(0)
                    acc=F(0)
                    for k in reversed(range(len(R))):
                        acc=acc*1+R[k]
                        if k>0: q[k-1]=acc
                    assert bern_nonneg(q,F(1) if kind=='first' else lo,hi), ('first/anch piece residual',s)
                else:
                    assert bern_nonneg(R,lo,hi), ('mid residual',s,lo,hi)
            # fix and bound, linear in r: check at endpoints (and strict bound)
            fixp=P((n,n,1,1)); assert bern_nonneg(fixp, lo if kind in ('mid','anch') else F(1), hi)
            bnd=[F(0)]
            for s,w in starts: bnd=padd(bnd,pscale(P(s),w))
            if kind=='anch':
                assert sum(bnd)==0
                # bnd(r)/(r-1) <0 on [lo,hi]: synthetic division then check endpoints of (at most linear) quotient via bernstein of -q
                q=[F(0)]*(len(bnd)-1); acc=F(0)
                for k in reversed(range(len(bnd))):
                    acc=acc+bnd[k]
                    if k>0: q[k-1]=acc
                assert bern_nonneg([-t for t in q],lo,hi) and all(sum(c*rr**k for k,c in enumerate(q))<0 for rr in (lo,hi)), 'anch bound'
            elif kind=='first':
                assert sum(bnd)==0
                slope=bnd[1] if len(bnd)>1 else F(0); assert slope<0, 'first bound'
            else:
                for rr in (lo,hi): assert sum(c*rr**k for k,c in enumerate(bnd))<0, 'mid bound'
        else:
            z=A; NV=len(z)//3; t1,t2,t3=z[:NV],z[NV:2*NV],z[2*NV:]
            th=[[F(0),x,y,w] for x,y,w in zip(t1,t2,t3)]   # poly in s
            def P(s): i,j,a,b=s; return Pfun(th,a,b,F(i,n),F(j,n))
            for s,l in T.items():
                i,j,a,b=s; D=(n*a-i)+(n*b-j); R=[F(-D)]
                Ps=P(s)
                for t,c0,c1 in l:
                    Pt=P(t)
                    # r*P = P/s : P has zero constant term
                    if c1:
                        assert Ps[0]==0 and Pt[0]==0
                        R=padd(R,pscale(padd(Ps[1:],pscale(Pt,-1)),c1))
                    if c0:
                        R=padd(R,pscale(padd(Ps,pscale(Pt[1:],-1)),c0))
                assert bern_nonneg(R,F(0),1/lo), ('inf residual',s)
            fixp=P((n,n,1,1)); assert fixp[0]==0 and bern_nonneg(fixp[1:],F(0),1/lo)
            bnd=[F(0)]
            for s,w in starts: bnd=padd(bnd,pscale(P(s),w))
            # bound = s*bnd(s); need bnd(s)<0 on (0,1/lo]: bnd = s o1 + s^2 o2 + s^3 o3
            bnd=bnd+[F(0)]*4
            assert bnd[0]==0 and bnd[1]==0, 'inf bound low orders'
            o2,o3=bnd[2],bnd[3]; assert o2<0 and o2+o3/lo<0
            hi=None
        covered.append((lo,hi))
    # coverage
    assert covered[0][0]==1
    for (a,b),(c,d) in zip(covered,covered[1:]): assert b is not None and b>=c, ('gap',b,c)
    assert covered[-1][1] is None
    return covered
if __name__=="__main__":
    args=sys.argv[1:]
    if args and args[0]=='--v2': PREFIX='cert2_n'; args=args[1:]
    for n in map(int,args):
        cov=check(n); print(f"n={n} (N={2*n+2}): VERIFIED exactly, {len(cov)} pieces cover (1,inf)")
