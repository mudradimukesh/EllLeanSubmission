"""A_S(r) = det M(r) * G(start_uniform, S) (nonneg coefficients by the matrix-forest theorem).
Numerator of -Q: sum_S A_S (-D_S) r^{N-m_S}. Compare positive (hub-free) vs negative (hub) mass per power of r."""
from flint import fmpz_mat, fmpq_mat, fmpq, fmpq_poly
from certify import lumped_system
from ratfun import newton
import sys
def run(n):
    reps, rows, levels, cvec = lumped_system(n); N=2*n+2
    idx={s:k for k,s in enumerate(reps)}; T=len(reps)
    # c (uniform start weights on lumped reps): (0,1,0,0) weight n/(n+1), (0,0,0,1) weight 1/(n+1)  (x N to keep integers: n, 1)
    xs=list(range(1,T+2)); vals={s:[] for s in reps}
    for r in xs:
        M=fmpz_mat(T,T)
        for s in reps:
            for t,(a0,a1) in rows[s][0].items(): M[idx[s],idx[t]]=a0+a1*r
        d=M.det()
        c=fmpq_mat(T,1); c[idx[(0,1,0,0)],0]=n; c[idx[(0,0,0,1)],0]=1
        y=fmpq_mat(M.transpose()).solve(c)          # y_S = sum_S0 c_S0 G(S0,S)
        for s in reps: vals[s].append(y[idx[s],0]*d)
    A={s:newton(xs,vals[s]) for s in reps}
    pos=fmpq_poly([0]); neg=fmpq_poly([0])
    for s in reps:
        i,j,a,b=s; D=(n*a-i)+(n*b-j); m=sum(s)
        term=A[s]*fmpq_poly([0]*(N-m)+[1])*(-D)
        if D<0: pos+=term
        elif D>0: neg+=-term
    allA_nonneg=all(all(A[s][k]>=0 for k in range(A[s].degree()+1)) for s in reps)
    tot=pos-neg
    deg=max(pos.degree(),neg.degree())
    ratios=[float(neg[k]/pos[k]) if pos[k]!=0 else (float('inf') if neg[k]!=0 else 0) for k in range(deg+1)]
    print(f"N={N}: all A_S have nonneg coeffs: {allA_nonneg}; total = pos - neg vanishes at r=1: {tot(1)==0}")
    print(f"   neg/pos mass per power of r: max {max(ratios):.4f}, min(>0) {min(x for x in ratios if x>0):.4f}")
    print(f"   overall neg/pos at r=1: {float(neg(1)/pos(1)):.6f}")
    return ratios
for n in (2,3,4):
    run(n)
