from weak import first_order
from flint import fmpq, fmpq_mat, fmpq_poly
import sys
data={}
for n in range(2,19):
    *_, p1 = first_order(n)
    N=2*n+2
    data[n]=fmpq(N-1,2*N)-p1
# fit gap = P(n)/Q(n), deg P = dp, deg Q = dq (Q monic-ish: q_dq = 1), using first points, test on rest
def fit(dp,dq):
    ns=sorted(data); use=ns[:dp+dq+1]; test=ns[dp+dq+1:]
    if len(test)<3: return None
    # unknowns p0..pdp, q0..q_{dq-1}; eq: P(n) - g Q(n) = 0 with q_dq = 1
    m=len(use); A=fmpq_mat(m,dp+1+dq); b=fmpq_mat(m,1)
    for row,n in enumerate(use):
        g=data[n]
        for k in range(dp+1): A[row,k]=fmpq(n)**k
        for k in range(dq): A[row,dp+1+k]=-g*fmpq(n)**k
        b[row,0]=g*fmpq(n)**dq
    try: sol=A.solve(b)
    except Exception: return None
    P=fmpq_poly([sol[k,0] for k in range(dp+1)]); Q=fmpq_poly([sol[dp+1+k,0] for k in range(dq)]+[1])
    if all(P(n)/Q(n)==data[n] for n in test): return P,Q
for tot in range(2,13):
    for dq in range(1,tot+1):
        dp=tot-dq
        r=fit(dp,dq)
        if r:
            P,Q=r; g=P.gcd(Q); P,Q=P/g,Q/g
            print("gap(n) = (",P,") / (",Q,")"); 
            print("factor num:", (P*P.denom()).factor() if P.degree()>0 else P, "\nfactor den:", (Q*Q.denom()).factor())
            sys.exit()
print("no low-degree fit")
