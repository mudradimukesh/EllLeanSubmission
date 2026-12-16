from shape_r import exact_x
from flint import fmpq, fmpq_mat
def degree_in_d(vals):
    """vals: list of (d, v). smallest polynomial degree fitting exactly."""
    for deg in range(0, len(vals)):
        A=fmpq_mat(len(vals),deg+1); b=fmpq_mat(len(vals),1)
        for r_,(d,v) in enumerate(vals):
            for c in range(deg+1): A[r_,c]=fmpq(d)**c
            b[r_,0]=v
        if len(vals)<=deg+1: return deg
        AT=A.transpose(); sol=(AT*A).solve(AT*b); res=A*sol-b
        if all(res[k,0]==0 for k in range(res.nrows())): return deg
    return None
for n in (4,6):
    for r in (fmpq(3,2), fmpq(5)):
        X=exact_x(n,r); N=2*n+2; C=1-r**(-N)
        worst={}
        for a in (0,1):
            for b in (0,1):
                for k in range(2*n+1):
                    vals=[]
                    for i in range(max(0,k-n),min(k,n)+1):
                        jj=k-i; s=(i,jj,a,b)
                        if s in X:
                            m=k+a+b; psi=(1-C*X[s])*r**m-1
                            vals.append((i-jj,psi))
                    if len(vals)>=4:
                        dg=degree_in_d(vals); worst[(a,b)]=max(worst.get((a,b),0),dg)
        print(f"n={n} r={r}: max degree in (i-j) needed per hub config:", worst)
