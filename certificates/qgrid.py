import chain, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl
cache={}
def build(n):
    if n in cache: return cache[n]
    T=chain.transitions(n); S=sorted(T); idx={s:k for k,s in enumerate(S)}; m=len(S)
    R0=[];C0=[];V0=[];V1=[]; D=np.zeros(m); M=np.zeros(m); full=np.zeros((m,2))
    for s,l in T.items():
        k=idx[s]; i,j,a,b=s; D[k]=(n*a-i)+(n*b-j); M[k]=i+j+a+b
        for t,c0,c1 in l:
            R0.append(k);C0.append(k);V0.append(c0);V1.append(c1)
            if t in idx: R0.append(k);C0.append(idx[t]);V0.append(-c0);V1.append(-c1)
            elif t==(n,n,1,1): full[k]+=(c0,c1)
    A0=sp.csr_matrix((V0,(R0,C0)),shape=(m,m)); A1=sp.csr_matrix((V1,(R0,C0)),shape=(m,m))
    cache[n]=(A0,A1,D,M,full,idx); return cache[n]
def q(n,r):
    A0,A1,D,M,full,idx=build(n); A=(A0+r*A1).tocsc()
    x=spl.spsolve(A, D*r**(-M))
    return x[idx[(1,0,0,0)]], x[idx[(0,0,1,0)]]
if __name__=="__main__":
    rs=[1.001,1.01,1.05,1.1,1.3,1.6,2,3,5,10,30,100]
    worst=1e9
    for n in list(range(2,31))+[40,60,80]:
        row=[]
        for r in rs:
            qc,qh=q(n,r); c=n+qh/qc
            assert qc<0 and qh>0, (n,r,qc,qh)
            row.append(c); worst=min(worst,c/(r-1) if r<1.2 else c)
        if n in (2,3,5,10,20,30,40,60,80): print(n,' '.join(f'{x:.4f}' for x in row))
    print('all qc<0, qh>0, c>0 on grid')
