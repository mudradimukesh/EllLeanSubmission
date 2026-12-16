"""Joint fixed-r certificate theta(n)=phi/n+chi/n^2+omega/n^3 across sample n; test at other n exactly."""
from fullr2 import build, NV, F, exactdot, rat
import numpy as np, sys, scipy.sparse as sps
from scipy.optimize import linprog
K=3
def blocks(n,r):
    A,B,a0,obj,fix=build(n)
    M=(A+r*B).astype(float); sc=1.0/np.maximum(np.abs(M).sum(1),1.0)
    rows=np.hstack([-(M*sc[:,None])/n**(k+1) for k in range(K)]+[np.ones((len(M),1))]); rhs=a0.astype(float)*sc
    fx=np.r_[np.concatenate([-fix.astype(float)/n**(k+1) for k in range(K)]),0.0]
    ob=np.r_[np.concatenate([obj.astype(float)*n/n**(k+1) for k in range(K)]),0.0]  # n^2 * bound ~ O(1)
    return rows,rhs,fx,ob
def solve(ns,r,frac=0.5):
    R=[];b=[];OB=[]
    for n in ns:
        rows,rhs,fx,ob=blocks(n,r); R.append(rows); b.append(rhs); R.append(fx[None,:]); b.append([-1e-12]); OB.append(ob)
    Aub=np.vstack(R); bub=np.concatenate(b); nz=K*NV
    # step1 minimise worst bound
    A1=np.vstack([np.hstack([Aub[:,:nz],np.zeros((len(Aub),1))])]+[np.r_[o[:nz],-1.0][None,:] for o in OB])
    b1=np.r_[bub,np.zeros(len(OB))]
    r1=linprog(np.r_[np.zeros(nz),1.0],A_ub=sps.csr_matrix(A1),b_ub=b1,bounds=[(None,None)]*(nz+1),method='highs')
    if r1.status!=0: return None,('step1',r1.status)
    A2=np.vstack([Aub]+[o[None,:] for o in OB]); b2=np.r_[bub,frac*r1.fun*np.ones(len(OB))]
    r2=linprog(np.r_[np.zeros(nz),-1.0],A_ub=sps.csr_matrix(A2),b_ub=b2,bounds=[(None,None)]*nz+[(0,1e-2)],method='highs')
    if r2.status!=0: return r1,('step2 failed',r2.status,r1.fun)
    return r2,('ok',r1.fun,r2.x[-1])
def exact_check(z,n,r):
    A,B,a0,obj,fix=build(n); r=F(r)
    th=[sum(F(z[k*NV+i])/n**(k+1) for k in range(K)) for i in range(NV)]
    a,L=exactdot(A,th); bb,_=exactdot(B,th)
    res=[F(int(x),L)+r*F(int(y),L)+int(c) for x,y,c in zip(a,bb,a0)]
    bound=sum(int(o)*t for o,t in zip(obj,th)); fx=sum(int(f)*t for f,t in zip(fix,th))
    return min(res)>=0, float(min(res)), float(bound), fx>=0
if __name__=="__main__":
    r=float(sys.argv[1])
    res,info=solve([30,40,50,60,80,100,130,160,200],r); print(info)
    if res is not None and res.status==0:
        z=rat(res.x[:K*NV],10**12)
        for n in [30,40,60,100,160,250,400]:
            print(n,exact_check(z,n,r),flush=True)
