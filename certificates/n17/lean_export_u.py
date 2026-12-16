"""Export uniform certificates to the token stream read by EllFormal/DataU.lean."""
import pickle, sys, sympy as sp
from fractions import Fraction as F
from cert2 import names
NAM=[str(s) for s in names]
e,u,sig,t,rho,s_=sp.symbols('e u sig t rho s',positive=True)
Fr=lambda q: sp.Rational(q.numerator,q.denominator)
def th1(E_):
    d=E_/(1+3*E_); tt={k:0 for k in NAM}; tt.update(a1=-d,b0=d,b1=-d,b2=-d,c0=2*d,c1=-d); return tt
def fam_bulk(fn):
    C=pickle.load(open(fn,'rb')); ra=Fr(C['ra']); h=Fr(C['h']); e0=sp.Rational(1,C['n0'])
    th={k:sp.Integer(0) for k in NAM}
    for (tp,k,q),z in zip(C['unk'],C['z']): th[q]+=e**k*(Fr(z) if tp=='z' else u*Fr(z))
    r=ra+u; Dn=2*r-1
    N={k:sp.expand(th[k]*Dn) for k in NAM}; N['b0']+=e; N['a1']-=e
    return dict(kind=0,ra=ra,p=(u,e),B1=(0,h),B2=(0,e0),n0=C['n0'],mode=0,N=N,Dn=sp.expand(Dn),E=e,rN=r,rD=1)
def fam_win(fn):
    C=pickle.load(open(fn,'rb')); S1=Fr(C['SIG']); e0=sp.Rational(1,C['n0'])
    t1=th1(e); Dn=1+3*e
    N={k:sp.expand(sp.cancel(t1[k]*Dn)) for k in NAM}
    for (k,j,q),z in zip(C['unk'],C['z']): N[q]=sp.expand(N[q]+Dn*sig*e*e**k*sig**j*Fr(z))
    return dict(kind=1,ra=0,p=(sig,e),B1=(0,S1),B2=(0,e0),n0=C['n0'],mode=0,N=N,Dn=sp.expand(Dn),E=e,rN=1+sig*e,rD=1)
def fam_mid(fn):
    C=pickle.load(open(fn,'rb')); T0=Fr(C['T0']); R0=Fr(C['RHO0'])
    E_=rho*t; t1=th1(E_); Phi={k:sp.Integer(0) for k in NAM}
    for (l,j,q),z in zip(C['unk'],C['z']): Phi[q]+=E_*rho**l*t**j*Fr(z)
    Phi['b0']+=-2*E_; Phi['a1']+=2*E_
    Dn=(1+3*E_)*(1+2*t)
    N={k:sp.expand(sp.cancel(t1[k]*Dn)+t*Phi[k]*(1+3*E_)) for k in NAM}
    return dict(kind=2,ra=0,p=(t,rho),B1=(0,T0),B2=(0,R0),n0=30,mode=0,N=N,Dn=sp.expand(Dn),E=E_,rN=1+t,rD=1)
def fam_inf(fn):
    C=pickle.load(open(fn,'rb')); S1=1/Fr(C['R0']); e0=sp.Rational(1,C['n0'])
    Dn=(1+e)*(2-s_)
    N={k:sp.Integer(0) for k in NAM}
    for (k,j,q),z in zip(C['unk'],C['z']): N[q]+=e**k*s_**j*Fr(z)*(2-s_)
    N['b0']+=e*s_*(1+e); N['a1']-=e*s_*(1+e)
    N={k:sp.expand(v) for k,v in N.items()}
    return dict(kind=3,ra=0,p=(s_,e),B1=(0,S1),B2=(0,e0),n0=C['n0'],mode=1,N=N,Dn=sp.expand(Dn),E=e,rN=1,rD=s_)

def quadP(N,X,Y,Z,a,b):
    g=lambda k: N[NAM[k]]
    if (a,b)==(0,0): return g(0)*(X+Y)*Z+g(1)*(X*X+Y*Y)+g(2)*X*Y
    if (a,b)==(1,0): return g(3)*Z*Z+g(4)*X*Z+g(5)*Y*Z+g(6)*X*X+g(7)*X*Y+g(8)*Y*Y
    if (a,b)==(0,1): return g(3)*Z*Z+g(4)*Y*Z+g(5)*X*Z+g(6)*Y*Y+g(7)*X*Y+g(8)*X*X
    return g(9)*Z*Z+g(10)*(X+Y)*Z+g(11)*(X*X+Y*Y)+g(12)*X*Y

def enc_poly2(expr,p1,p2):
    P=sp.Poly(sp.expand(expr),p1,p2)
    d1=P.degree(p1) if not P.is_zero else -1
    out=[d1+1]
    for a in range(d1+1):
        row=[P.coeff_monomial(p1**a*p2**b) for b in range((P.degree(p2) if not P.is_zero else 0)+1)]
        while row and row[-1]==0: row.pop()
        out+=[len(row)]+[tok(c) for c in row]
    return out
def tok(c):
    c=sp.Rational(c); return str(c.p) if c.q==1 else f'{c.p}/{c.q}'
def bx(lo,hi):
    lo=sp.Rational(lo); hi=sp.Rational(hi); q=sp.ilcm(lo.q,hi.q); return [str(lo*q),str(hi*q),str(q)]

def export(fam):
    p1,p2=fam['p']; E=fam['E']; N=fam['N']
    B=quadP(N,E,0,1,0,0)+quadP(N,0,E,1,0,0)+E*(quadP(N,0,0,1,1,0)+quadP(N,0,0,1,0,1))
    B=sp.Poly(sp.expand(B),p1,p2)
    k1=min(m[0] for m in B.monoms()); k2=min(m[1] for m in B.monoms())
    Q=sp.expand(-B.as_expr()/(p1**k1*p2**k2))
    toks=[fam['kind'],tok(fam['ra'])]+bx(*fam['B1'])+bx(*fam['B2'])+[fam['n0'],fam['mode']]
    for k in NAM: toks+=enc_poly2(N[k],p1,p2)
    toks+=enc_poly2(fam['Dn'],p1,p2)+[k1,k2]+enc_poly2(Q,p1,p2)
    return ' '.join(map(str,toks)), (k1,k2)

if __name__=="__main__":
    fams=[('win',fam_win('ucwin_0.00_3.00_30.pkl')),('mid',fam_mid('ucmid_0.050_0.333.pkl'))]
    for fn in open('bulk_chain.txt').read().split(): fams.append((fn,fam_bulk(fn)))
    fams.append(('inf',fam_inf('ucinf_12.000_30.pkl')))
    for name,f in fams:
        s,ks=export(f)
        tag=name.replace('.pkl','').replace('.','_')
        open(f'lean/data/u_{tag}.txt','w').write(s)
        print(name,'bound strip exps',ks,len(s),flush=True)
