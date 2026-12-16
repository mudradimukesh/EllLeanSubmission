from certify import certify, pmul, psub, trim
from R_large import strip
import sys, pickle
for n in range(int(sys.argv[1]), int(sys.argv[2])+1):
    ok,P,Q = certify(n, log=lambda m: None); N=2*n+2
    num = psub(pmul([0]*(N-1)+[N], Q), pmul(P, [1]*N))
    c,e1,e0,e2 = strip(trim(num))
    if c[-1]<0: c=[-x for x in c]
    pickle.dump(dict(n=n,R=c,e=(e1,e0,e2),Q=Q,P=P), open(f'Rd_{n}.pkl','wb'))
    print(n, len(c)-1, e1,e0,e2, min(c)>0, flush=True)
