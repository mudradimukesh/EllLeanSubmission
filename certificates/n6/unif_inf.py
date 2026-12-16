"""Uniform-in-n certificate for r >= R0 (s=1/r in [0,1/R0]) and n >= n0.
theta_q = sum_{k=1..3} e^k sum_{j=1..3} s^j z_{kjq};  forced: e^1-part of b0 = s/(2-s), a1 = -s/(2-s)  (= +-1/(2r-1)).
Residual R (scaled rates) times e^2 * s * (2-s) is polynomial in (x,y,s,e)."""
import sys, pickle, time
from fractions import Fraction as F
from ufast import *
from exactlp import solve_exact, solve_exact2, solve_exact3
JORD=3; KORD=5
UNK=[(k,j,q) for k in range(1,KORD+1) for j in range(1,JORD+1) for q in NAMES if not (k==1 and q in ('b0','a1'))]
IDX={v:i for i,v in enumerate(UNK)}
def convert_s(P,shift_e,shift_s):
    """sympy Poly in x,y,n,r -> dict in (x,y,s,e): n=1/e, r=1/s, times e^shift_e s^shift_s."""
    out={}
    for (a,b,c,d),cf in P.terms():
        k=(a,b,shift_s-d,shift_e-c); assert k[2]>=0 and k[3]>=0
        out[k]=out.get(k,0)+toF(cf)
    return {k:v for k,v in out.items() if v!=0}
TWOMS={(0,0,0,0):F(2),(0,0,1,0):F(-1)}   # (2-s)
ONEE={(0,0,0,0):F(1),(0,0,0,1):F(1)}     # (1+e)
def combo(bas,shift_e,shift_s):
    conv={q:convert_s(bas[q],shift_e,shift_s) for q in NAMES}
    # theta = [ sum e^k s^j z ]/(1+e) + forced e s/(2-s) ; multiply rows by (2-s)(1+e)
    per=[pmul(pmul(conv[q],{(0,0,j,k):F(1)}),TWOMS) for (k,j,q) in UNK]
    const=pmul(pmul(convert_s(bas['const'],shift_e,shift_s),TWOMS),ONEE) if 'const' in bas else {}
    for q,sg in (('b0',1),('a1',-1)):
        const=padd(const,pmul(pmul(conv[q],{(0,0,1,1):F(sg)}),ONEE))
    return per,const
def build(R0,K,n0,eq_starts=False):
    S1=F(1)/F(R0); e0=F(1,n0); b=basis(); V=[];c=[]; EQ=[];EQD=[]
    def add_rows(per,const,dims,ranges,neg=False,delta=0):
        polys=per+[const]; allk=[k for p in polys for k in p]
        if not allk: return
        mp=min(k[3] for k in allk); ms=min(k[2] for k in allk)
        polys=[{(a,bb,cc-ms,d-mp):v for (a,bb,cc,d),v in p.items()} for p in polys]
        Bc=bernstein(polys,ranges,dims)
        for col in range(Bc.shape[1]):
            row=list(Bc[:-1,col]); cst=Bc[-1,col]
            if neg: row=[-t for t in row]; cst=-cst-delta
            V.append(row); c.append(cst)
    for hh in CONF:
        per,const=combo(b[hh],2,1)
        for i in range(K):
            for j in range(K):
                if hh==(0,0) and (i,j)==(0,0): continue
                xs={(0,0,0,1):F(i)} if i else {}; ys={(0,0,0,1):F(j)} if j else {}
                pp=[subst_xy(p,xs,ys) for p in per]; cc=subst_xy(const,xs,ys)
                if eq_starts and ((hh==(0,0) and (i,j) in ((1,0),(0,1))) or (hh==(1,0) and (i,j)==(0,0))):
                    allk=[k for p in pp+[cc] for k in p]; ms=min(k[2] for k in allk)
                    for kk in sorted(set(k for k in allk if k[2]==ms)):
                        row=[p.get(kk,0) for p in pp]; cst=cc.get(kk,0)
                        if any(t!=0 for t in row): EQ.append(row); EQD.append(cst)
                add_rows(pp,cc,[2,3],[(0,S1),(0,e0)])
        Ke={(0,0,0,1):F(K)}
        XI={(1,0,0,0):F(1)}; XIy={(0,1,0,0):F(1)}
        xbox=padd(Ke,padd(XI,{(1,0,0,1):F(-K)})); ybox=padd(Ke,padd(XIy,{(0,1,0,1):F(-K)}))
        # edge strips: x = i e fixed (i<K), y in [K e,1]   (and symmetric for hub (1,0))
        for i in range(K):
            xs={(0,0,0,1):F(i)} if i else {}
            add_rows([subst_xy(p,xs,ybox) for p in per],subst_xy(const,xs,ybox),[1,2,3],[(0,1),(0,S1),(0,e0)])
            if hh==(1,0):
                ys={(0,0,0,1):F(i)} if i else {}
                add_rows([subst_xy(p,xbox,ys) for p in per],subst_xy(const,xbox,ys),[0,2,3],[(0,1),(0,S1),(0,e0)])
        # bulk box: x,y >= K e
        add_rows([subst_xy(p,xbox,ybox) for p in per],subst_xy(const,xbox,ybox),[0,1,2,3],[(0,1),(0,1),(0,S1),(0,e0)])
    aux=b['aux']
    per,const=combo(aux['fix'],0,0)
    add_rows(per,const,[2,3],[(0,S1),(0,e0)])
    # bound: OBJ*r*n converted with shift_e=1 gives OBJ*r = sum_starts P ; need sum_starts P < 0 for s in (0,S1], e in (0,e0]
    per,const=combo(aux['obj'],1,0)
    # sum P = e*s*(...) ; require coefficient structure: divide by e*s, then leading (e^0 or s^0) parts...
    # require: all terms with e^1 (i.e. leading in e) vanish identically?  impose equalities for e^1 s^j coefficients, j<=2 (true ~ s^3)
    E=[];D=[]
    keys=set(kk for p in per+[const] for kk in p)
    for kk in sorted(keys):
        if kk[3]<=1 or kk[2]<=1:
            row=[p.get(kk,0) for p in per]; cst=const.get(kk,0)
            if any(t!=0 for t in row): E.append(row); D.append(cst)
            else: assert cst==0,(kk,cst)
    per2=[{(a,bb,cc-2,d-2):v for (a,bb,cc,d),v in p.items() if d>=2 and cc>=2} for p in per]
    const2={(a,bb,cc-2,d-2):v for (a,bb,cc,d),v in const.items() if d>=2 and cc>=2}
    nb=len(V)
    add_rows(per2,const2,[2,3],[(0,S1),(0,e0)],neg=True,delta=F(1,10**9))
    return V,c,E+EQ,D+EQD
if __name__=="__main__":
    R0=F(sys.argv[1]); K=int(sys.argv[2]); n0=int(sys.argv[3])
    t0=time.time(); V,c,E,D=build(R0,K,n0)
    z,info=solve_exact3(V,c,E,D,len(UNK))
    print(f'r>={R0} n>={n0} K={K}: {info} ({len(V)} rows, {time.time()-t0:.1f}s)',flush=True)
    if z: pickle.dump(dict(R0=R0,K=K,n0=n0,unk=UNK,z=z),open(f'ucinf_{float(R0):.3f}_{n0}.pkl','wb'))
