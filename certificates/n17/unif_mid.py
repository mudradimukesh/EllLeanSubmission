"""Uniform intermediate certificate: t=r-1 in [0,T0], rho=e/t in [0,RHO0] (e=1/n=rho*t).
theta = theta1 + t*Phi, theta1 exact (coeffs (+-1,2)*e/(1+3e)).
Phi_s = e * sum_{l<=LO, j<=JO} rho^l t^j z_{ljs}  /(1+2t)   with forced rho^0 parts: Phi_b0 -> -2e/(1+2t), Phi_a1 -> +2e/(1+2t)
     (i.e. z_{0,j,b0}, z_{0,j,a1} fixed so that rho^0 part equals forced value).
R/t = B(theta1) + (A+B)Phi + t B Phi ; rows multiplied by (1+3e)(1+2t) and e-power shift.
Slots: (x,y,t,rho)."""
import sys, pickle, time, sympy as sp
from fractions import Fraction as F
from ufast import *
from unif_win import AB_split, TH1
from exactlp import solve_exact, solve_exact2
LO=2; JO=3; LEVT=1
UNK=[(l,j,s) for l in range(LO+1) for j in range(JO+1) for s in NAMES if not (l==0 and s in ('b0','a1'))]
IDX={v:i for i,v in enumerate(UNK)}
def conv_e(P,shift):
    """Poly in x,y,n -> dict in (x,y,t,rho) with n=1/(rho t), times (rho t)^shift."""
    out={}
    for (a,b,c,d),cf in P.terms():
        assert d==0
        p=shift-c; assert p>=0
        k=(a,b,p,p); out[k]=out.get(k,0)+toF(cf)
    return out
E1={(0,0,1,1):F(1)}                 # e = rho*t
ONE3E={(0,0,0,0):F(1),(0,0,1,1):F(3)}
ONE2T={(0,0,0,0):F(1),(0,0,1,0):F(2)}
def build(T0,RHO0,K,shift=2):
    T0=F(T0); RHO0=F(RHO0); b=basis(); V=[];c=[]; EQ=[];EQD=[]; global LAB; LAB=[]; cur=['']
    def add_rows(per,const,dims,ranges,neg=False,delta=0,levt=0):
        polys=per+[const]; allk=[k for p in polys for k in p]
        if not allk: return
        mt=min(k[2] for k in allk); mr=min(k[3] for k in allk)
        polys=[{(a,bb,cc-mt,d-mr):v for (a,bb,cc,d),v in p.items()} for p in polys]
        for _ in range(levt):
            keys=sorted(set(k for p in polys for k in p if k[2]==0))
            for kk in keys:
                row=[p.get(kk,0) for p in polys[:-1]]; cst=polys[-1].get(kk,0)
                if any(t_!=0 for t_ in row): EQ.append(row); EQD.append(cst)
                elif cst!=0: raise ValueError('inconsistent')
            polys=[{(a,bb,cc-1,d):v for (a,bb,cc,d),v in p.items() if cc>=1} for p in polys]
        Bc=bernstein(polys,ranges,dims)
        shp=[max([max([k[dm] for k in p] or [0]) for p in polys] or [0])+1 for dm in dims]
        import numpy as _np
        for col in range(Bc.shape[1]):
            row=list(Bc[:-1,col]); cst=Bc[-1,col]
            if neg: row=[-t_ for t_ in row]; cst=-cst-delta
            V.append(row); c.append(cst); LAB.append((cur[0],tuple(int(q) for q in _np.unravel_index(col,shp))))
    def phi_terms(Q):
        """Given per-name dict polys Q[s] (linear operator applied to unit theta_s), return per-unknown polys and
        the constant from forced parts, for Phi = e*sum rho^l t^j z /(1+2t)  (we multiply by (1+2t) outside)."""
        per=[pmul(pmul(Q[s],E1),{(0,0,j,l):F(1)}) for (l,j,s) in UNK]
        const={}
        for s,sg in (('b0',-2),('a1',2)): const=padd(const,pmul(Q[s],{(0,0,1,1):F(sg)}))   # forced e*(-+2)
        return per,const
    for hh in CONF:
        bas=b[hh]; Aq={};Bq={}
        for s in NAMES:
            A_,B_=AB_split(bas[s]); Aq[s]=conv_e(A_,shift); Bq[s]=conv_e(B_,shift)
        # theta1 part: (1+3e)(1+2t) * B(theta1) = (1+2t) * sum cf*e*B_s
        cst=None; c0={}
        for s,cf in TH1.items(): c0=padd(c0,pmul(Bq[s],{(0,0,1,1):F(cf)}))
        c0=pmul(c0,ONE2T)
        # Phi part: (1+3e)*[(A+B)Phi*(1+2t) + t B Phi*(1+2t)]  -> with Phi*(1+2t) = e*sum(...) + forced
        Q={s:padd(padd(Aq[s],Bq[s]),pmul(Bq[s],{(0,0,1,0):F(1)})) for s in NAMES}   # (A+B) + t B
        per,cphi=phi_terms(Q)
        per=[pmul(p,ONE3E) for p in per]; cphi=pmul(cphi,ONE3E)
        const=padd(c0,cphi)
        for i in range(K):
            for j in range(K):
                if hh==(0,0) and (i,j)==(0,0): continue
                xs={(0,0,1,1):F(i)} if i else {}; ys={(0,0,1,1):F(j)} if j else {}
                cur[0]=(hh,'in',i,j)
                add_rows([subst_xy(p,xs,ys) for p in per],subst_xy(const,xs,ys),[2,3],[(0,T0),(0,RHO0)],levt=LEVT)
        for wb in (['x','y'] if hh==(1,0) else ['x']):
            Ke={(0,0,1,1):F(K)}
            if wb=='x': xs=padd(Ke,padd({(1,0,0,0):F(1)},{(1,0,1,1):F(-K)})); ys=Y
            else: ys=padd(Ke,padd({(0,1,0,0):F(1)},{(0,1,1,1):F(-K)})); xs=X
            cur[0]=(hh,'out',wb)
            add_rows([subst_xy(p,xs,ys) for p in per],subst_xy(const,xs,ys),[0,1,2,3],[(0,1),(0,1),(0,T0),(0,RHO0)],levt=LEVT)
    aux=b['aux']; cur[0]='fix'
    Qf={s:conv_e(sp.Poly(aux['fix'][s].as_expr(),x,y,n,r),0) for s in NAMES}
    per,const=phi_terms(Qf); add_rows(per,const,[2,3],[(0,T0),(0,RHO0)])
    cur[0]='bound'
    Qo={s:conv_e(sp.Poly(aux['obj'][s].as_expr(),x,y,n,r),1) for s in NAMES}   # sum_starts P
    per,const=phi_terms(Qo)
    # obj.Phi*(1+2t) = e*(...) ; rho^0 part (fixed-r leading order) must vanish identically in t -> equalities; then divide by rho
    allk=[k for p in per+[const] for k in p]; mt=min(k[2] for k in allk); mr=min(k[3] for k in allk)
    per=[{(a,bb,cc-mt,d-mr):v for (a,bb,cc,d),v in p.items()} for p in per]; const={(a,bb,cc-mt,d-mr):v for (a,bb,cc,d),v in const.items()}
    for kk in sorted(set(k for p in per+[const] for k in p if k[3]==0)):
        row=[p.get(kk,0) for p in per]; cst=const.get(kk,0)
        if any(t_!=0 for t_ in row): EQ.append(row); EQD.append(cst)
        elif cst!=0: print('WARNING bound rho^0 const',kk,cst)
    per=[{(a,bb,cc,d-1):v for (a,bb,cc,d),v in p.items() if d>=1} for p in per]; const={(a,bb,cc,d-1):v for (a,bb,cc,d),v in const.items() if d>=1}
    add_rows(per,const,[2,3],[(0,T0),(0,RHO0)],neg=True,delta=F(1,10**9))
    return V,c,EQ,EQD
if __name__=="__main__":
    T0=F(sys.argv[1]); RHO0=F(sys.argv[2]); K=int(sys.argv[3])
    t0=time.time(); V,c,EQ,EQD=build(T0,RHO0,K)
    z,info=solve_exact2(V,c,EQ,EQD,len(UNK))
    print(f'mid t<={T0} rho<={RHO0} K={K}: {info} ({len(V)} rows, {len(EQ)} eqs, {time.time()-t0:.1f}s)',flush=True)
    if z: pickle.dump(dict(T0=T0,RHO0=RHO0,K=K,unk=UNK,z=z),open(f'ucmid_{float(T0):.3f}_{float(RHO0):.3f}.pkl','wb'))
