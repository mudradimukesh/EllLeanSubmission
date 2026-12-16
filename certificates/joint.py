"""Joint certificate across several n: theta(n,r) = sum_k (phi_k + (r-ra) phi'_k) / n^k, k=1..K, on [ra,rb]."""
from fullr import build, NV, F, dot, rat
import numpy as np, sys
from scipy.optimize import linprog
def rows_for(n,ra,h,K):
    rows,obj,fixv=build(n)
    nz=2*K*NV
    def expand(vec,deriv):  # theta = sum_k n^{-k}(phi_k + u phi'_k) -> coefficient vector over z for "vec . theta" (deriv=0 phi part, 1 phi' part)
        out=[0.0]*nz
        for k in range(K):
            off=(2*k+deriv)*NV
            for i in range(NV): out[off+i]=float(vec[i])/n**(k+1)
        return out
    V=[];c=[]
    for av,a0,bv in rows:
        c0a=[a+ra*b for a,b in zip(av,bv)]; c1a=list(bv); c1p=[a+ra*b for a,b in zip(av,bv)]; c2p=list(bv)
        e0=np.array(expand(c0a,0)); e1=np.array(expand(c1a,0))+np.array(expand(c1p,1)); e2=np.array(expand(c2p,1))
        for w in ([1,0,0],[1,h/2,0],[1,h,h*h]):
            V.append(w[0]*e0+w[1]*e1+w[2]*e2); c.append(float(a0))
    fix0=np.array(expand(fixv,0)); fix1=np.array(expand(fixv,1))
    ob0=np.array(expand(obj,0)); ob1=np.array(expand(obj,1))
    return V,c,(fix0,fix1),(ob0,ob1)
def joint(ns,ra,rb,K=3):
    h=rb-ra; nz=2*K*NV
    A=[];b=[]; scale=[]
    for n in ns:
        V,c,(f0,f1),(o0,o1)=rows_for(n,ra,h,K)
        sc=1.0/n**3     # residual scale normalisation
        for v,cc in zip(V,c): A.append(list(-v*sc)+[1.0]); b.append(cc*sc)
        for w in (0,h): A.append(list(-(f0+w*f1))+[0.0]); b.append(-1e-12)
        for w in (0,h): A.append(list((o0+w*o1)*n*n)+[0.0]); b.append(-1e-9)   # bound*n^2 <= -small
    res=linprog([0.0]*nz+[-1.0],A_ub=np.array(A),b_ub=np.array(b),bounds=[(None,None)]*nz+[(0,1e-6)],method='highs')
    return res
if __name__=="__main__":
    ra,rb=float(sys.argv[1]),float(sys.argv[2])
    res=joint([20,40,80],ra,rb)
    print('status',res.status,'slack',res.x[-1] if res.status==0 else None)
    if res.status==0: np.save(f'joint_{ra}_{rb}.npy',res.x)
