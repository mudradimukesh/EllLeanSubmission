"""Export uniform families (n0 given) as Lean `FamK` terms with integer data."""
import sys, pickle, sympy as sp, glob, os
from math import lcm, ceil
from fractions import Fraction as F
sys.path.insert(0,'/home/claude/ell')
import lean_export_u as LU
from cert2 import names
NAM=[str(s) for s in names]

def bern_min(poly,vars_,ranges):
    import itertools
    from math import comb
    P=sp.Poly(sp.expand(poly),*vars_)
    degs=[P.degree(v) for v in vars_]
    t=sp.symbols('t0:%d'%len(vars_))
    Q=sp.Poly(sp.expand(P.as_expr().subs({v:lo+(hi-lo)*ti for v,ti,(lo,hi) in zip(vars_,t,ranges)},simultaneous=True)),*t)
    terms=Q.terms(); best=None
    for idx in itertools.product(*[range(d+1) for d in degs]):
        val=sp.Integer(0)
        for mon,c in terms:
            if all(m<=k for m,k in zip(mon,idx)):
                w=sp.Integer(1)
                for m,k,d in zip(mon,idx,degs): w*=sp.Rational(comb(k,m),comb(d,m))
                val+=w*c
        best=val if best is None or val<best else best
    return best

def rows(expr,p1,p2):
    P=sp.Poly(sp.expand(expr),p1,p2)
    if P.is_zero: return []
    d1=P.degree(p1); d2=P.degree(p2); out=[]
    for a in range(d1+1):
        row=[P.coeff_monomial(p1**a*p2**b) for b in range(d2+1)]
        while row and row[-1]==0: row.pop()
        out.append(row)
    return out
def lit_rows(rs): return '['+', '.join('['+', '.join(str(int(c)) for c in r)+']' for r in rs)+']'
def bx(lo,hi):
    lo=sp.Rational(lo); hi=sp.Rational(hi); q=sp.ilcm(lo.q,hi.q); return f'⟨{lo*q}, {hi*q}, {q}, 0⟩'

def export(fam):
    p1,p2=fam['p']; E=fam['E']; N=fam['N']; Dn=fam['Dn']
    L=1
    for e in list(N.values())+[Dn]:
        for c in sp.Poly(sp.expand(e),p1,p2).coeffs(): L=lcm(L,int(sp.Rational(c).q))
    Ni={k:sp.expand(N[k]*L) for k in NAM}; Dni=sp.expand(Dn*L)
    B=LU.quadP(Ni,E,0,1,0,0)+LU.quadP(Ni,0,E,1,0,0)+E*(LU.quadP(Ni,0,0,1,1,0)+LU.quadP(Ni,0,0,1,0,1))
    B=sp.Poly(sp.expand(B),p1,p2)
    k1=min(m[0] for m in B.monoms()); k2=min(m[1] for m in B.monoms())
    Q=sp.expand(-B.as_expr()/(p1**k1*p2**k2))
    mn=bern_min(Q,[p1,p2],[fam['B1'],fam['B2']])
    assert mn>0, mn
    dQ=int(ceil(1/mn))+1
    mnD=bern_min(Dni,[p1,p2],[fam['B1'],fam['B2']]); assert mnD>=1, mnD
    ra=sp.Rational(fam['ra'])
    return ('{ kind := %d, raN := %d, raD := %d, B1 := %s, B2 := %s, mode := %d, N := [%s], Dn := %s, k1 := %d, k2 := %d, Q := %s, dQ := %d }'
            %(fam['kind'],ra.p,ra.q,bx(*fam['B1']),bx(*fam['B2']),fam['mode'],', '.join(lit_rows(rows(Ni[k],p1,p2)) for k in NAM),
              lit_rows(rows(Dni,p1,p2)),k1,k2,lit_rows(rows(Q,p1,p2)),dQ))

if __name__=="__main__":
    d=sys.argv[1]; out=sys.argv[2]; n0s=sys.argv[3] if len(sys.argv)>3 else os.path.basename(d)[1:]
    fams=[('win',LU.fam_win(f'{d}/ucwin_0.00_3.00_{n0s}.pkl')),('mid',LU.fam_mid(f'{d}/ucmid_0.050_0.333.pkl'))]
    bulks=sorted(glob.glob(f'{d}/uc_*_{n0s}.pkl'),key=lambda f: float(os.path.basename(f).split('_')[1]))
    for f in bulks: fams.append((os.path.basename(f),LU.fam_bulk(f)))
    fams.append(('inf',LU.fam_inf(glob.glob(f'{d}/ucinf_*.pkl')[0])))
    res=[]
    for name,f in fams:
        res.append((name,export(f))); print(name,len(res[-1][1]),flush=True)
    pickle.dump(res,open(out,'wb'))
