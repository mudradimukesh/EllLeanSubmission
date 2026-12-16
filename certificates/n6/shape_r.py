from certify import lumped_system
from flint import fmpq_mat, fmpq
def exact_x(n, r):
    reps, rows, levels, cvec = lumped_system(n)
    idx={s:k for k,s in enumerate(reps)}; T=len(reps)
    M=fmpq_mat(T,T); b=fmpq_mat(T,1)
    for s in reps:
        offs,(c0,c1)=rows[s]
        for t,(a0,a1) in offs.items(): M[idx[s],idx[t]]=a0+a1*r
        b[idx[s],0]=c0+c1*r
    x=M.solve(b); X={}
    for s in reps:
        X[s]=x[idx[s],0]; X[(s[1],s[0],s[3],s[2])]=x[idx[s],0]
    X[(0,0,0,0)]=fmpq(0); X[(n,n,1,1)]=fmpq(1)
    return X
def test(n, r, d1, d2, bases):
    X=exact_x(n,r)
    funcs=[]
    for a in (0,1):
        for b in (0,1):
            for base in bases:
                for p in range(d1+1):
                    for q in range(d1+1-p):
                        funcs.append((a,b,base,p,q))
    pts=list(X.items())
    A=fmpq_mat(len(pts),len(funcs)); B=fmpq_mat(len(pts),1)
    for row,(s,v) in enumerate(pts):
        i,j,a,bb=s
        for c,(fa,fb,base,p,q) in enumerate(funcs):
            if (a,bb)==(fa,fb):
                A[row,c]=base(i,j)*fmpq(i)**p*fmpq(j)**q
        B[row,0]=v
    AT=A.transpose()
    try: sol=(AT*A).solve(AT*B)
    except Exception: return "singular"
    res=A*sol-B
    return all(res[k,0]==0 for k in range(res.nrows()))
r=fmpq(2)
for d in range(0,5):
    bases=[lambda i,j: fmpq(1), lambda i,j: r**(-(i+j))]
    print("deg",d,"{1, r^-(i+j)} x poly:", test(6,r,d,d,bases))
for d in range(0,4):
    bases=[lambda i,j: fmpq(1), lambda i,j: r**(-i), lambda i,j: r**(-j), lambda i,j: r**(-(i+j))]
    print("deg",d,"{1,r^-i,r^-j,r^-(i+j)} x poly:", test(6,r,d,d,bases))
