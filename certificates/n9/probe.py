from ratfun import build, eval_system, newton
from flint import fmpq_mat, fmpq_poly, fmpz_poly
import sys
for n in (2,3,4,5,6):
    reps, idx, rows = build(n); T=len(reps); N=2*n+2
    xs,Ps,Qs=[],[],[]
    for r in range(1,T+2):
        M,b=eval_system(rows,T,r); d=M.det(); x=fmpq_mat(M).solve(fmpq_mat(b))
        phi=(2*n*x[idx[(0,1,0,0)],0]+2*x[idx[(0,0,0,1)],0])/N
        xs.append(r); Qs.append(d); Ps.append(phi*d)
    P=newton(xs,Ps); Q=newton(xs,Qs); g=P.gcd(Q)
    gz = fmpz_poly([int((g*g.denom())[k].p) for k in range(g.degree()+1)]) if g.degree()>0 else None
    print("N",N,"deg g",g.degree(), "factor g:", fmpz_poly(gz.coeffs()).factor() if gz is not None else None)
    Qz=Q*Q.denom()
    print("   max bits Q coeff", max(abs(int((Qz)[k].p)).bit_length() for k in range(Q.degree()+1)))
