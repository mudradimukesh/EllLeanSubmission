from ratfun import phi_rational, numerator_gap
from flint import fmpz_poly, fmpq_poly
def zpoly(p):
    d = p.denom(); q = p*d
    return fmpz_poly([int(q[k].p) for k in range(q.degree()+1)])
res={}
for n in range(2,9):
    P,Q,T = phi_rational(n); N=2*n+2
    num_t,_ = numerator_gap(n,P,Q)
    z = zpoly(num_t)
    divisor = fmpz_poly([0,1]) * fmpz_poly([1,1])**(N-1)
    Rt, rem = divmod(z, divisor)
    assert rem == 0
    Rr = fmpz_poly([int(c) for c in fmpq_poly([Rt[k] for k in range(Rt.degree()+1)])(fmpq_poly([-1,1])).numer().coeffs()]) if False else None
    Rq = fmpq_poly([Rt[k] for k in range(Rt.degree()+1)])
    Rr = Rq(fmpq_poly([-1,1]))
    ct=[Rt[k] for k in range(Rt.degree()+1)]
    cr=[Rr[k] for k in range(Rr.degree()+1)]
    print(f"N={N}: T={T}, deg R={Rt.degree()}; R in t all >0: {all(c>0 for c in ct)}; R in r: +{sum(c>0 for c in cr)} -{sum(c<0 for c in cr)} 0:{sum(c==0 for c in cr)}")
    res[n]=(ct,cr)
import pickle; pickle.dump(res, open("Rpolys.pkl","wb"))
