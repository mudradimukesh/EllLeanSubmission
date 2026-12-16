"""Fast uniform-in-n certificate on r in [ra,ra+h], n >= n0.  theta_s = sum_{k=1..3} e^k (z_ks + u w_ks), forced e-coeff of
b0 = 1/(2r-1), a1 = -1/(2r-1).  All residuals multiplied by e^2*(2r-1)."""
import sys, pickle, time, numpy as np
from fractions import Fraction as F
from ufast import *
from exactlp import solve_exact
KORD=3
def unknowns():
    unk=[]
    for k in range(1,KORD+1):
        for s in NAMES:
            if k==1 and s in ('b0','a1'): continue
            unk+=[('z',k,s),('w',k,s)]
    return unk
UNK=unknowns(); IDX={v:i for i,v in enumerate(UNK)}
def lin_combo(bas,ra,shift,extra_factor):
    """Given basis dict {name: sympy Poly} (+ 'const'), return (list of dict polys per unknown, const dict poly),
    including forced terms, multiplied by e^shift and extra_factor (dict poly)."""
    conv={s:pmul(convert(bas[s],ra,shift),extra_factor) for s in NAMES}
    const=pmul(convert(bas['const'],ra,shift),extra_factor) if 'const' in bas else {}
    twor1={(0,0,0,0):F(2*ra-1),(0,0,1,0):F(2)}
    # forced: e*(+-1)/(2r-1) : we multiply everything by (2r-1) via extra_factor, so forced contributes +-e * conv_s/(2r-1)
    # implemented by: conv computed with extra_factor=(2r-1); forced term = +-e*convert(bas[s])*(extra/(2r-1))
    per=[None]*len(UNK)
    for (t,k,s),i in IDX.items():
        mon={(0,0,0,k):F(1)} if t=='z' else {(0,0,1,k):F(1)}
        per[i]=pmul(conv[s],mon)
    return per,const,conv
def build(ra,h,K,n0):
    ra=F(ra); h=F(h); e0=F(1,n0); b=basis()
    twor1={(0,0,0,0):F(2*ra-1),(0,0,1,0):F(2)}
    V=[];c=[]
    def add_rows(per,const,dims,ranges):
        polys=per+[const]
        # strip common min power of e
        allk=[k for p in polys for k in p]
        if not allk: return
        mp=min(k[3] for k in allk)
        if mp>0: polys=[{(a,bb,cc,d-mp):v for (a,bb,cc,d),v in p.items()} for p in polys]
        Bc=bernstein(polys,ranges,dims)
        for col in range(Bc.shape[1]):
            row=list(Bc[:-1,col]); cst=Bc[-1,col]
            V.append(row); c.append(cst)
    for hh in CONF:
        bas=b[hh]
        per,const,conv=lin_combo(bas,ra,2,twor1)
        # forced terms: e*(+-1)*conv_s/(2r-1) * (2r-1) = +-e*convert(bas[s]) (without twor1)
        for s,sg in (('b0',1),('a1',-1)):
            const=padd(const,pmul(convert(bas[s],ra,2),{(0,0,0,1):F(sg)}))
        # inner lattice
        for i in range(K):
            for j in range(K):
                if hh==(0,0) and (i,j)==(0,0): continue
                xs={(0,0,0,1):F(i)} if i else {}; ys={(0,0,0,1):F(j)} if j else {}
                pp=[subst_xy(p,xs,ys) for p in per]; cc=subst_xy(const,xs,ys)
                add_rows(pp,cc,[2,3],[(0,h),(0,e0)])
        boxes=['x','y'] if hh==(1,0) else ['x']
        XI={(1,0,0,0):F(1)}
        for wb in boxes:
            # x = K e + (1-K e) xi   (xi uses slot 0 when wb=='x'; slot 1 when wb=='y')
            if wb=='x':
                xs=padd({(0,0,0,1):F(K)},padd(XI,{(1,0,0,1):F(-K)})); ys=Y
            else:
                XIy={(0,1,0,0):F(1)}; ys=padd({(0,0,0,1):F(K)},padd(XIy,{(0,1,0,1):F(-K)})); xs=X
            pp=[subst_xy(p,xs,ys) for p in per]; cc=subst_xy(const,xs,ys)
            add_rows(pp,cc,[0,1,2,3],[(0,1),(0,1),(0,h),(0,e0)])
    # fix: FIXC(theta)*(2r-1)/e >= 0
    aux=b['aux']
    per,const,_=lin_combo({**aux['fix'],'const':None} if False else aux['fix'],ra,0,twor1)
    const={}
    for s,sg in (('b0',1),('a1',-1)): const=padd(const,pmul(convert(aux['fix'][s],ra,0),{(0,0,0,1):F(sg)}))
    per=[{(a,bb,cc,d-1):v for (a,bb,cc,d),v in p.items()} for p in per]; const={(a,bb,cc,d-1):v for (a,bb,cc,d),v in const.items()}
    add_rows(per,const,[2,3],[(0,h),(0,e0)])
    # bound: OBJ*r*(2r-1) with n=1/e: e^1 coefficient must vanish (equalities), rest/e^2 <= -delta
    per,const,_=lin_combo(aux['obj'],ra,1,twor1)
    const={}
    for s,sg in (('b0',1),('a1',-1)): const=padd(const,pmul(convert(aux['obj'][s],ra,1),{(0,0,0,1):F(sg)}))
    E=[];D=[]
    # collect e^1 coefficients per u-power
    upows=set(k[2] for p in per+[const] for k in p if k[3]==1)
    for up in upows:
        row=[sum(v for k,v in p.items() if k[3]==1 and k[2]==up) for p in per]; cst=sum(v for k,v in const.items() if k[3]==1 and k[2]==up)
        if any(x!=0 for x in row): E.append(row); D.append(cst)
        else: assert cst==0
    assert all(k[3]>=1 for p in per+[const] for k in p)
    per2=[{(a,bb,cc,d-2):-v for (a,bb,cc,d),v in p.items() if d>=2} for p in per]; const2={(a,bb,cc,d-2):-v for (a,bb,cc,d),v in const.items() if d>=2}
    nb=len(V)
    add_rows(per2,const2,[2,3],[(0,h),(0,e0)])
    for k in range(nb,len(V)): c[k]=c[k]-F(1,10**7)
    return V,c,E,D
if __name__=="__main__":
    ra=F(sys.argv[1]); h=F(sys.argv[2]); K=int(sys.argv[3]); n0=int(sys.argv[4])
    t0=time.time(); V,c,E,D=build(ra,h,K,n0); tb=time.time()-t0
    z,info=solve_exact(V,c,E,D,len(UNK))
    print(f'r in [{ra},{ra+h}] n>={n0} K={K}: {info}  ({len(V)} rows; build {tb:.1f}s, total {time.time()-t0:.1f}s)',flush=True)
    if z: pickle.dump(dict(ra=ra,h=h,K=K,n0=n0,unk=UNK,z=z),open(f'uc_{float(ra):.5f}_{float(ra+h):.5f}_{n0}.pkl','wb'))
