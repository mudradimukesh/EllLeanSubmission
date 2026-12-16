from shape_r import exact_x
from flint import fmpq
from fractions import Fraction
import sys
rs=[fmpq(11,10), fmpq(3,2), fmpq(2), fmpq(5), fmpq(20)]
print("n    N   " + "  ".join(f"r={str(r):>5}" for r in rs) + "   (values: N^2 * (Phi0 - Phi_l))")
for n in [3,5,8,12,16,20,25]:
    N=2*n+2; row=[]
    for r in rs:
        X=exact_x(n,r)
        phil=(n*X[(1,0,0,0)]+n*X[(0,1,0,0)]+X[(0,0,1,0)]+X[(0,0,0,1)])/N
        phi0=(1-1/r)/(1-r**(-N))
        row.append(float((phi0-phil))*N*N)
    print(f"{n:<4} {N:<3} " + "  ".join(f"{v:9.4f}" for v in row), flush=True)
