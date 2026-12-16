# First-order (weak selection) analysis: x = x0 + t x1, r = 1 + t.
from fractions import Fraction as F
from flint import fmpq_mat, fmpq
from certify import lumped_system
import itertools, sys

def first_order(n):
    reps, rows, levels, cvec = lumped_system(n)
    idx = {s:k for k,s in enumerate(reps)}; T=len(reps); N=2*n+2
    M0=fmpq_mat(T,T); M1=fmpq_mat(T,T); b0=fmpq_mat(T,1); b1=fmpq_mat(T,1)
    for s in reps:
        k=idx[s]; offs,(c0,c1)=rows[s]
        # M(r) = A + r B ; at r=1+t: M(1) + t B
        for t,(a,b) in offs.items():
            M0[k,idx[t]]+=a+b; M1[k,idx[t]]+=b
        b0[k,0]=c0+c1; b1[k,0]=c1
    x0=M0.solve(b0)
    x1=M0.solve(b1 - M1*x0)
    val=lambda x: (cvec[(0,1,0,0)]*x[idx[(0,1,0,0)],0] + cvec[(0,0,0,1)]*x[idx[(0,0,0,1)],0])/N
    return reps, idx, x0, x1, val(x0), val(x1)

if __name__ == "__main__":
  for n in range(2, int(sys.argv[1])+1):
      reps, idx, x0, x1, p0, p1 = first_order(n)
      N=2*n+2
      moran1 = fmpq(N-1, 2*N)
      print(f"n={n} N={N}: Phi'(1)={p1}  Moran {(N-1)}/{2*N}  gap={moran1-p1} ({float(moran1-p1):.3e})")
