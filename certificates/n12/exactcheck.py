"""Robust LP (max uniform slack with bound <= half optimum), rationalize, verify EXACTLY on the true chain
(independent of symbolic residual code): psi(s)=r^{-m}P_ab(i/n,j/n) at all states incl. absorbing,
check -L psi >= D r^{-m} on every transient state, psi(fix)>=psi(ext), and uniform bound < 0."""
from cert2p import *
import cert2p
from fractions import Fraction as F
import chain
def robust(nv,rv):
    res,_=pointwise(nv,rv); Bstar=res.fun
    _=pointwise  # reuse matrices: rebuild
    F_=cert2p._pc[0]; A=[];b=[]
    for h in CONF:
        cf,cst=F_[h]
        for i in range(nv+1):
            for j in range(nv+1):
                if (h,i,j) in (((0,0),0,0),((1,1),nv,nv)): continue
                X,Y=i/nv,j/nv
                A.append([-float(f(nv,rv,X,Y)) for f in cf]+[1.0]); b.append(float(cst(nv,rv,X,Y)))
    lin,obj,fixc=numeric(3)
    A.append([-float(f(nv,rv)) for f in fixc]+[0.0]); b.append(0.0)
    c=[float(f(nv,rv)) for f in obj]
    A.append(c+[0.0]); b.append(0.5*Bstar)
    cc=[0.0]*len(c)+[-1.0]
    r2=linprog(cc,A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*len(c)+[(0,1)],method='highs')
    return r2.x[:-1], r2.x[-1], Bstar
def Pval(th,a,b,X,Y):
    v=dict(zip([str(s) for s in names],th))
    a1,a2,a3=v['a1'],v['a2'],v['a3']; b0,b1,b2,b3,b4,b5=[v[f'b{k}'] for k in range(6)]; c0,c1,c2,c3=[v[f'c{k}'] for k in range(4)]
    if (a,b)==(0,0): return a1*(X+Y)+a2*(X**2+Y**2)+a3*X*Y
    if (a,b)==(1,0): return b0+b1*X+b2*Y+b3*X**2+b4*X*Y+b5*Y**2
    if (a,b)==(0,1): return b0+b1*Y+b2*X+b3*Y**2+b4*X*Y+b5*X**2
    return c0+c1*(X+Y)+c2*(X**2+Y**2)+c3*X*Y
def verify(nv,rv,th):
    th=[F(t).limit_denominator(10**12) for t in th]; rv=F(rv).limit_denominator(10**6)
    psi=lambda s: rv**(-(sum(s)))*Pval(th,s[2],s[3],F(s[0],nv),F(s[1],nv))
    T=chain.transitions(nv); worst=None
    for s,l in T.items():
        lhs=sum((c0+c1*rv)*(psi(s)-psi(t)) for t,c0,c1 in l)
        i,j,a,b=s; D=(nv*a-i)+(nv*b-j)
        slack=lhs-D*rv**(-(i+j+a+b))
        if worst is None or slack<worst: worst=slack
    fixok = psi((nv,nv,1,1))>=psi((0,0,0,0))
    N=2*nv+2
    bound = nv*(psi((1,0,0,0))+psi((0,1,0,0)))+psi((0,0,1,0))+psi((0,0,0,1)) - N*psi((0,0,0,0))
    return worst>=0, fixok, float(bound), float(worst)
if __name__=="__main__":
    for nv in [17,25,40]:
        N=2*nv+2
        for rv in [1+0.25/N,1+2/N,1.2,2.0,7.0,50.0]:
            th,t,B=robust(nv,rv)
            ok,fx,bd,w=verify(nv,rv,th)
            print(f"n={nv} r={rv:.5f}: exact residual>=0 {ok}, psi(fix)>=psi(ext) {fx}, exact bound {bd:.3e} (LP opt {B:.3e})",flush=True)
