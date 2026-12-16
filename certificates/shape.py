from weak import first_order
from flint import fmpq_mat, fmpq
import itertools, sys
def try_fit(n, deg, which):
    reps, idx, x0, x1, *_ = first_order(n)
    x = x0 if which==0 else x1
    # expand to all states using symmetry (x(i,j,a,b) = x(j,i,b,a))
    pts=[]
    for s in reps:
        pts.append((s, x[idx[s],0])); pts.append(((s[1],s[0],s[3],s[2]), x[idx[s],0]))
    mons=[(p,q,al,be) for p in range(deg+1) for q in range(deg+1-p) for al in (0,1) for be in (0,1)]
    A=fmpq_mat(len(pts),len(mons)); b=fmpq_mat(len(pts),1)
    for r,(s,v) in enumerate(pts):
        i,j,a,bb=s
        for c,(p,q,al,be) in enumerate(mons):
            A[r,c]=fmpq(i)**p*fmpq(j)**q*fmpq(a)**al*fmpq(bb)**be
        b[r,0]=v
    # least squares exactness check via normal equations
    AT=A.transpose()
    try:
        sol=(AT*A).solve(AT*b)
    except Exception as e:
        return None
    res=A*sol-b
    return all(res[k,0]==0 for k in range(res.nrows())), sol, mons
for which in (0,1):
    for deg in range(1,7):
        out=try_fit(6,deg,which)
        if out and out[0]:
            print(f"x{which}: exact polynomial of degree {deg} in (i,j) with hub bits"); break
    else:
        print(f"x{which}: not a polynomial of degree <=6")
