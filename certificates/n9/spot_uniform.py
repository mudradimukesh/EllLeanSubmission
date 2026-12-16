"""Independent spot checks of uniform certificates on the TRUE chain (chain.transitions via fullr2.build)."""
import pickle, sys, random, glob, re
from fractions import Fraction as F
from fullr2 import build, exactdot, NV
NAMES=['a1','a2','a3','b0','b1','b2','b3','b4','b5','c0','c1','c2','c3']
def th1(n):
    d=F(1,n+3); t={s:F(0) for s in NAMES}; t['a1']=-d; t['b0']=d; t['b1']=-d; t['b2']=-d; t['c0']=2*d; t['c1']=-d; return t
def theta_bulk(C,n,r):
    e=F(1,n); u=r-C['ra']; th={s:F(0) for s in NAMES}
    for (t,k,s),z in zip(C['unk'],C['z']): th[s]+= e**k*(z if t=='z' else u*z)
    th['b0']+=e/(2*r-1); th['a1']-=e/(2*r-1); return th
def theta_win(C,n,r):
    e=F(1,n); u=r-1; sig=u/e; t=th1(n)
    for (k,j,s),z in zip(C['unk'],C['z']): t[s]+= u*e**k*sig**j*z
    return t
def theta_mid(C,n,r):
    e=F(1,n); tt=r-1; rho=e/tt; t=th1(n); Phi={s:F(0) for s in NAMES}
    for (l,j,s),z in zip(C['unk'],C['z']): Phi[s]+= e*rho**l*tt**j*z
    Phi['b0']+=-2*e; Phi['a1']+=2*e
    for s in NAMES: t[s]+= tt*Phi[s]/(1+2*tt)
    return t
def theta_inf(C,n,r):
    e=F(1,n); s_=1/r; th={s:F(0) for s in NAMES}
    for (k,j,q),z in zip(C['unk'],C['z']): th[q]+= e**k*s_**j*z/(1+e)
    th['b0']+=e*s_/(2-s_); th['a1']-=e*s_/(2-s_); return th
def check(th,n,r):
    A,B,a0,obj,fix=build(n); tv=[th[s] for s in NAMES]
    a,L=exactdot(A,tv); b,_=exactdot(B,tv)
    worst=min(F(int(x),L)+r*F(int(y),L)+int(c) for x,y,c in zip(a,b,a0))
    bound=sum(int(o)*t for o,t in zip(obj,tv)); fx=sum(int(f)*t for f,t in zip(fix,tv))
    return worst>=0 and fx>=0 and bound<0, float(worst), float(bound)
if __name__=="__main__":
    random.seed(1); bad=0; tot=0
    ns=[30,31,37,50,64,99,150,257]
    # bulk pieces from sweep log
    pieces=[]
    for fn in sorted(glob.glob('uc_*_30.pkl')):
        C=pickle.load(open(fn,'rb')); pieces.append((C['ra'],C['ra']+C['h']))
        for n in random.sample(ns,2):
            r=C['ra']+C['h']*F(random.randint(0,100),100)
            ok,w,bd=check(theta_bulk(C,n,r),n,r); tot+=1; bad+= (not ok)
            if not ok: print('FAIL bulk',fn,n,float(r),w,bd)
    # coverage chain [21/20, 12]
    cur=F(21,20); 
    while cur<12:
        nxt=max([b for a,b in pieces if a<=cur<b],default=None)
        if nxt is None: print('COVERAGE GAP at',float(cur)); break
        cur=nxt
    else: print('bulk coverage [1.05,12] OK')
    C=pickle.load(open('ucwin_0.00_3.00_30.pkl','rb'))
    for n in ns:
        for sg in (F(1,10),F(1),F(29,10)):
            r=1+sg/n; ok,w,bd=check(theta_win(C,n,r),n,r); tot+=1; bad+=(not ok)
            if not ok: print('FAIL win',n,float(sg),w,bd)
    C=pickle.load(open('ucmid_0.050_0.333.pkl','rb'))
    for n in ns:
        for tt in (F(3,n)*F(101,100),F(1,50),F(1,20)):
            if tt*n<3: continue
            r=1+tt; ok,w,bd=check(theta_mid(C,n,r),n,r); tot+=1; bad+=(not ok)
            if not ok: print('FAIL mid',n,float(tt),w,bd)
    C=pickle.load(open('ucinf_12.000_30.pkl','rb'))
    for n in ns:
        for r in (F(12),F(25),F(1000),F(10**6)):
            ok,w,bd=check(theta_inf(C,n,r),n,r); tot+=1; bad+=(not ok)
            if not ok: print('FAIL inf',n,float(r),w,bd)
    print(f'spot checks: {tot-bad}/{tot} passed')
