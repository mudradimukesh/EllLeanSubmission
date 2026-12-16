"""Uniform window certificate: r = 1 + sigma*e, sigma in [0,SIG], e in [0,1/n0].
theta = theta1 + u*Phi, u=r-1=sigma e, theta1 exact (=D/(n(n+3))), Phi_s = sum_{k=1..KO} e^k sum_{j=0..JO} sigma^j z_{kjs}.
R/u = B(theta1) + (A+B)(Phi) + u B(Phi)  (times (1+3e) and e^2 scaling).  Need >=0; obj.Phi<0; fix.Phi>=0."""
import sys, pickle, time, sympy as sp
from fractions import Fraction as F
from ufast import *
from exactlp import solve_exact, solve_exact2
KO=3; JO=2; LEV=1
UNK=[(k,j,s) for k in range(1,KO+1) for j in range(JO+1) for s in NAMES]
IDX={v:i for i,v in enumerate(UNK)}
TH1={'a1':-1,'b0':1,'b1':-1,'b2':-1,'c0':2,'c1':-1}   # times e/(1+3e)
def AB_split(P):
    """sympy Poly in x,y,n,r (linear in r) -> (A part, B part) as sympy Polys in x,y,n."""
    A=sp.Poly(0,x,y,n,r); B=sp.Poly(0,x,y,n,r)
    for (a,b,c,d),cf in P.terms():
        mon=sp.Poly(cf*x**a*y**b*n**c,x,y,n,r)
        if d==0: A+=mon
        elif d==1: B+=mon
        else: raise ValueError
    return A,B
def conv_n(P,shift):
    """Poly in x,y,n,(r absent) -> dict in (x,y,sigma,e) with n=1/e, times e^shift."""
    out={}
    for (a,b,c,d),cf in P.terms():
        assert d==0
        k=(a,b,0,shift-c); assert k[3]>=0, k
        out[k]=out.get(k,0)+toF(cf)
    return out
def build(SIG,K,n0,shift=2,SIGA=0):
    SIGA=F(SIGA); SIG=F(SIG); e0=F(1,n0); b=basis(); V=[];c=[]; LAB=[]; cur=['']; EQ=[];EQD=[]
    ONE3E={(0,0,0,0):F(1),(0,0,0,1):F(3)}
    def add_rows(per,const,dims,ranges,neg=False,delta=0,lev=0):
        polys=per+[const]; allk=[k for p in polys for k in p]
        if not allk: return
        mp=min(k[3] for k in allk)
        polys=[{(a,bb,cc,d-mp):v for (a,bb,cc,d),v in p.items()} for p in polys]
        if SIGA!=0 and 2 in dims:
            sh={(0,0,0,0):SIGA,(0,0,1,0):F(1)}; pw=[{(0,0,0,0):F(1)}]
            newp=[]
            for p in polys:
                q={}
                for (a,bb,cc,d),v in p.items():
                    while len(pw)<=cc: pw.append(pmul(pw[-1],sh))
                    q=padd(q,pmul(pw[cc],{(a,bb,0,d):v}))
                newp.append(q)
            polys=newp
        for _ in range(lev):
            keys=sorted(set(k for p in polys for k in p if k[3]==0))
            for kk in keys:
                row=[p.get(kk,0) for p in polys[:-1]]; cst=polys[-1].get(kk,0)
                if any(t!=0 for t in row): EQ.append(row); EQD.append(cst)
                elif cst!=0: raise ValueError('inconsistent forced zero')
            polys=[{(a,bb,cc,d-1):v for (a,bb,cc,d),v in p.items() if d>=1} for p in polys]
        Bc=bernstein(polys,ranges,dims)
        shp=[max([max([k[dm] for k in p] or [0]) for p in polys] or [0])+1 for dm in dims]
        import numpy as _np
        for col in range(Bc.shape[1]):
            row=list(Bc[:-1,col]); cst=Bc[-1,col]
            if neg: row=[-t for t in row]; cst=-cst-delta
            V.append(row); c.append(cst); LAB.append((cur[0],_np.unravel_index(col,shp)))
    for hh in CONF:
        bas=b[hh]
        Aq={};Bq={}
        for s in NAMES:
            A_,B_=AB_split(bas[s]); Aq[s]=conv_n(A_,shift); Bq[s]=conv_n(B_,shift)
        # const = (1+3e) * B(theta1) = sum_s coef_s * e * B_s
        const={}
        for s,cf in TH1.items(): const=padd(const,pmul(Bq[s],{(0,0,0,1):F(cf)}))
        # check exactness: A(th1)+a0+B(th1)=0  -> skip (verified symbolically before)
        per=[]
        for (k,j,s) in UNK:
            ABs=padd(Aq[s],Bq[s])
            term=pmul(ABs,{(0,0,j,k):F(1)})                     # (A+B) * e^k sigma^j
            term=padd(term,pmul(Bq[s],{(0,0,j+1,k+1):F(1)}))     # u*B*e^k sigma^j, u=sigma e
            per.append(pmul(term,ONE3E))
        for i in range(K):
            for j in range(K):
                if hh==(0,0) and (i,j)==(0,0): continue
                xs={(0,0,0,1):F(i)} if i else {}; ys={(0,0,0,1):F(j)} if j else {}
                cur[0]=(hh,'inner',i,j)
                add_rows([subst_xy(p,xs,ys) for p in per],subst_xy(const,xs,ys),[2,3],[(0,SIG-SIGA),(0,e0)],lev=LEV)
        for wb in (['x','y'] if hh==(1,0) else ['x']):
            if wb=='x': xs=padd({(0,0,0,1):F(K)},padd({(1,0,0,0):F(1)},{(1,0,0,1):F(-K)})); ys=Y
            else: ys=padd({(0,0,0,1):F(K)},padd({(0,1,0,0):F(1)},{(0,1,0,1):F(-K)})); xs=X
            cur[0]=(hh,'outer',wb)
            add_rows([subst_xy(p,xs,ys) for p in per],subst_xy(const,xs,ys),[0,1,2,3],[(0,1),(0,1),(0,SIG-SIGA),(0,e0)],lev=LEV)
    aux=b['aux']; cur[0]='fixbound'
    # fix.Phi >= 0  (FIXC linear in theta, no r)
    per=[pmul(conv_n(sp.Poly(aux['fix'][s].as_expr(),x,y,n,r),0),{(0,0,j,k):F(1)}) for (k,j,s) in UNK]
    add_rows(per,{},[2,3],[(0,SIG-SIGA),(0,e0)])
    # obj.Phi < 0 : aux['obj'] = OBJ*r*n = n*sum_starts P ; use shift 1 -> sum_starts P
    per=[pmul(conv_n(sp.Poly(aux['obj'][s].as_expr(),x,y,n,r),1),{(0,0,j,k):F(1)}) for (k,j,s) in UNK]
    add_rows(per,{},[2,3],[(0,SIG-SIGA),(0,e0)],neg=True,delta=F(1,10**9))
    return V,c,LAB,EQ,EQD
if __name__=="__main__":
    SIG=F(sys.argv[1]); K=int(sys.argv[2]); n0=int(sys.argv[3]); SIGA=F(sys.argv[4]) if len(sys.argv)>4 else F(0)
    t0=time.time(); V,c,LAB,EQ,EQD=build(SIG,K,n0,SIGA=SIGA)
    z,info=solve_exact2(V,c,EQ,EQD,len(UNK))
    print(f'window sigma in [{SIGA},{SIG}], n>={n0}, K={K}: {info} ({len(V)} rows, {time.time()-t0:.1f}s)',flush=True)
    if z: pickle.dump(dict(SIGA=SIGA,SIG=SIG,K=K,n0=n0,unk=UNK,z=z),open(f'ucwin_{float(SIGA):.2f}_{float(SIG):.2f}_{n0}.pkl','wb'))
