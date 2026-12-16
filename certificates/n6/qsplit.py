import chain, numpy as np, sys
def qsplit(n,r):
    T=chain.transitions(n); S=sorted(T); idx={s:k for k,s in enumerate(S)}; m=len(S)
    A=np.zeros((m,m)); b=np.zeros(m)
    for s,l in T.items():
        k=idx[s]
        for t,c0,c1 in l:
            w=c0+c1*r; A[k,k]+=w
            if t in idx: A[k,idx[t]]-=w
        i,j,a,bb=s; D=(n*a-i)+(n*bb-j); b[k]=D*r**(-(i+j+a+bb))
    q=np.linalg.solve(A,b)
    return q[idx[(1,0,0,0)]], q[idx[(0,0,1,0)]]
for n in [2,3,5,10,20]:
    for r in [1.05,1.5,3.0]:
        qc,qh=qsplit(n,r); N=2*n+2
        print(f"n={n:2d} r={r}: Q from clique start {qc:+.3e}, from hub start {qh:+.3e}, uniform {(2*n*qc+2*qh)/N:+.3e}")

def fixprob(n,r):
    T=chain.transitions(n); S=sorted(T); idx={s:k for k,s in enumerate(S)}; m=len(S)
    A=np.zeros((m,m)); b=np.zeros(m); full=(n,n,1,1)
    for s,l in T.items():
        k=idx[s]
        for t,c0,c1 in l:
            w=c0+c1*r; A[k,k]+=w
            if t in idx: A[k,idx[t]]-=w
            elif t==full: b[k]+=w
    x=np.linalg.solve(A,b); return x[idx[(1,0,0,0)]], x[idx[(0,0,1,0)]]
print('---')
for n in [2,5,10,20,40]:
    xc,xh=fixprob(n,1.0)
    qc,qh=qsplit(n,1.5)
    print(f"n={n}: neutral fix prob hub/clique = {xh/xc:.4f}   -Qhub/Qclique (r=1.5) = {-qh/qc:.4f}   n = {n}")
