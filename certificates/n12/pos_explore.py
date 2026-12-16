from ratfun import phi_rational, numerator_gap
from flint import fmpz_poly, fmpq_poly
import sys
def zpoly(p):  # fmpq_poly -> primitive fmpz_poly
    d = p.denom(); q = p*d
    return fmpz_poly([int(q[k].p) for k in range(q.degree()+1)])
for n in range(2,7):
    P,Q,T = phi_rational(n)
    num_t, den_t = numerator_gap(n, P, Q)          # in t
    num_r = num_t(fmpq_poly([-1,1]))               # back to r
    zt, zr = zpoly(num_t), zpoly(num_r)
    ct = [zt[k] for k in range(zt.degree()+1)]
    cr = [zr[k] for k in range(zr.degree()+1)]
    print(f"N={2*n+2}: deg {zt.degree()}; t-coeffs all >=0: {all(c>=0 for c in ct)}; r-coeffs signs: +{sum(c>0 for c in cr)} -{sum(c<0 for c in cr)}")
    fac = zt.factor()
    print("   factorization in t:", [(str(f) if f.degree()<4 else f'deg{f.degree()}', e) for f,e in fac[1]])
    print("   first t-coeffs:", ct[:6], " last:", ct[-3:])
