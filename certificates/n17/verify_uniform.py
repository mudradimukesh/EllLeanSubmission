"""Independent verifier for uniform certificates (sympy polynomials + sympy Bernstein; no ufast / no LP code).
For each family we build theta(n,r) from its definition, form the residual RES (proven identical to the chain residual),
clear positive denominators, divide out the maximal powers of the small parameters, and check Bernstein coefficients >= 0
on the same region decomposition used by the builder. Also checks fix>=0 and bound<0 conditions."""
import sympy as sp, pickle, sys, itertools
from math import comb
from cert2 import RES, names, n, r, x, y, CONF, OBJ, FIXC
NAM=[str(s) for s in names]
def bern_min(poly,vars_,ranges):
    P=sp.Poly(sp.expand(poly),*vars_)
    if P.is_zero: return sp.Integer(0)
    degs=[P.degree(v) for v in vars_]
    t=sp.symbols('t0:%d'%len(vars_))
    Q=sp.Poly(sp.expand(P.as_expr().subs({v:lo+(hi-lo)*ti for v,ti,(lo,hi) in zip(vars_,t,ranges)},simultaneous=True)),*t)
    terms=Q.terms(); best=None
    for idx in itertools.product(*[range(d+1) for d in degs]):
        val=0
        for mon,c in terms:
            if all(m<=k for m,k in zip(mon,idx)):
                w=sp.Integer(1)
                for m,k,d in zip(mon,idx,degs): w*=sp.Rational(comb(k,m),comb(d,m))
                val+=w*c
        if best is None or val<best: best=val
    return best
def strip(expr,vars_small):
    """divide by maximal monomial in vars_small dividing expr (exact)."""
    P=sp.Poly(sp.expand(expr),*vars_small)
    mins=[min(m[i] for m in P.monoms()) for i in range(len(vars_small))]
    div=1
    for v,m in zip(vars_small,mins): div*=v**m
    q=sp.expand(sp.cancel(expr/div)); return q
Fr=lambda q: sp.Rational(q.numerator,q.denominator)
def th1(e):
    d=e/(1+3*e); t={s:0 for s in NAM}; t.update(a1=-d,b0=d,b1=-d,b2=-d,c0=2*d,c1=-d); return t
def check_family(theta,subsr,small,regions_inner,regions_box,fixdom,bounddom,clear):
    """theta: dict name->expr ; subsr: substitution for r and n ; small: list of small symbols for stripping;
    clear: positive expression to multiply by to clear denominators."""
    worst=None; ok=True
    for h in CONF:
        R=RES[h].subs({sp.Symbol(s):theta[s] for s in NAM}).subs(subsr)
        R=sp.expand(sp.cancel(sp.together(R)*clear))
        num,den=sp.fraction(sp.factor(R)) if False else (R,1)
        for (i,j,vars_,ranges,xs,ys) in regions_inner(h)+regions_box(h):
            pe=sp.expand(R.subs({x:xs,y:ys},simultaneous=True))
            if pe==0: continue
            pe=strip(pe,small)
            m=bern_min(pe,vars_,ranges)
            if m<0: ok=False; print('  NEG',h,(i,j),float(m))
            worst=m if worst is None else min(worst,m)
    fx=sp.expand(sp.cancel(sp.together(FIXC.subs({sp.Symbol(s):theta[s] for s in NAM}).subs(subsr))*clear))
    fx=strip(fx,small); mfx=bern_min(fx,*fixdom)
    rv_=r.subs(subsr)
    ob=sp.expand(sp.cancel(sp.together(OBJ.subs({sp.Symbol(s):theta[s] for s in NAM}).subs(subsr))*clear*rv_))
    ob=strip(ob,small); mob=bern_min(-ob,*bounddom)
    print('  residual min Bernstein',float(worst),' fix min',float(mfx),' -bound min',float(mob))
    return ok and mfx>=0 and mob>0

e,u,sig,t,rho,s_,xi,eta=sp.symbols('e u sig t rho s xi eta',positive=True)
K=4
def boxes_xy(h,small_e_expr,vars_tail,ranges_tail,strips=False):
    """region list for given h: inner points and outer boxes (builder-style), with e expressed by small_e_expr."""
    E_=small_e_expr; inner=[]; box=[]
    for i in range(K):
        for j in range(K):
            if h==(0,0) and (i,j)==(0,0): continue
            inner.append((i,j,vars_tail,ranges_tail,i*E_,j*E_))
    X_=K*E_+(1-K*E_)*xi; Y_=K*E_+(1-K*E_)*eta
    if not strips:
        box.append(('box','x',[xi,y]+vars_tail,[(0,1),(0,1)]+ranges_tail,X_,y))
        if h==(1,0): box.append(('box','y',[x,eta]+vars_tail,[(0,1),(0,1)]+ranges_tail,x,Y_))
    else:
        for i in range(K):
            box.append(('strip',i,[eta]+vars_tail,[(0,1)]+ranges_tail,i*E_,Y_))
            if h==(1,0): box.append(('strip',-i,[xi]+vars_tail,[(0,1)]+ranges_tail,X_,i*E_))
        box.append(('box','xy',[xi,eta]+vars_tail,[(0,1),(0,1)]+ranges_tail,X_,Y_))
    return inner,box
def run_bulk(fn):
    C=pickle.load(open(fn,'rb')); ra=Fr(C['ra']); h=Fr(C['h']); e0=sp.Rational(1,C['n0'])
    th={s:0 for s in NAM}
    for (tp,k,s),z in zip(C['unk'],C['z']): th[s]+=e**k*(Fr(z) if tp=='z' else u*Fr(z))
    th['b0']+=e/(2*r-1); th['a1']-=e/(2*r-1)
    th={k:v.subs(r,ra+u) if hasattr(v,'subs') else v for k,v in th.items()}
    subsr={n:1/e,r:ra+u}; clear=e**3*(2*(ra+u)-1)
    ok=check_family(th,subsr,[u,e],lambda hh:boxes_xy(hh,e,[u,e],[(0,h),(0,e0)])[0],lambda hh:boxes_xy(hh,e,[u,e],[(0,h),(0,e0)])[1],
                    ([u,e],[(0,h),(0,e0)]),([u,e],[(0,h),(0,e0)]),clear)
    return ok
def run_win(fn):
    C=pickle.load(open(fn,'rb')); S0=Fr(C['SIGA']); S1=Fr(C['SIG']); e0=sp.Rational(1,C['n0']); assert S0==0
    th=th1(e)
    for (k,j,s),z in zip(C['unk'],C['z']): th[s]=th[s]+sig*e*e**k*sig**j*Fr(z)
    subsr={n:1/e,r:1+sig*e}; clear=e**3*(1+3*e)
    return check_family(th,subsr,[sig,e],lambda hh:boxes_xy(hh,e,[sig,e],[(0,S1),(0,e0)])[0],lambda hh:boxes_xy(hh,e,[sig,e],[(0,S1),(0,e0)])[1],
                        ([sig,e],[(0,S1),(0,e0)]),([sig,e],[(0,S1),(0,e0)]),clear)
def run_mid(fn):
    C=pickle.load(open(fn,'rb')); T0=Fr(C['T0']); R0=Fr(C['RHO0'])
    E_=rho*t; th=th1(E_); Phi={s_n:0 for s_n in NAM}
    for (l,j,s),z in zip(C['unk'],C['z']): Phi[s]+=E_*rho**l*t**j*Fr(z)
    Phi['b0']+=-2*E_; Phi['a1']+=2*E_
    for s in NAM: th[s]=th[s]+t*Phi[s]/(1+2*t)
    subsr={n:1/(rho*t),r:1+t}; clear=(rho*t)**3*(1+3*rho*t)*(1+2*t)
    return check_family(th,subsr,[t,rho],lambda hh:boxes_xy(hh,E_,[t,rho],[(0,T0),(0,R0)])[0],lambda hh:boxes_xy(hh,E_,[t,rho],[(0,T0),(0,R0)])[1],
                        ([t,rho],[(0,T0),(0,R0)]),([t,rho],[(0,T0),(0,R0)]),clear)
def run_inf(fn):
    C=pickle.load(open(fn,'rb')); S1=1/Fr(C['R0']); e0=sp.Rational(1,C['n0'])
    th={s:0 for s in NAM}
    for (k,j,q),z in zip(C['unk'],C['z']): th[q]+=e**k*s_**j*Fr(z)/(1+e)
    th['b0']+=e*s_/(2-s_); th['a1']-=e*s_/(2-s_)
    subsr={n:1/e,r:1/s_}; clear=e**3*s_*(2-s_)*(1+e)
    return check_family(th,subsr,[s_,e],lambda hh:boxes_xy(hh,e,[s_,e],[(0,S1),(0,e0)],strips=True)[0],
                        lambda hh:boxes_xy(hh,e,[s_,e],[(0,S1),(0,e0)],strips=True)[1],([s_,e],[(0,S1),(0,e0)]),([s_,e],[(0,S1),(0,e0)]),clear)
if __name__=="__main__":
    kind,fn=sys.argv[1],sys.argv[2]
    ok={'bulk':run_bulk,'win':run_win,'mid':run_mid,'inf':run_inf}[kind](fn)
    print(kind,fn,'VERIFIED' if ok else 'FAILED')
