import sys, time, pickle
from fractions import Fraction as F
from unif2 import build, UNK
from exactlp import solve_exact
n0=int(sys.argv[1]); r=F(sys.argv[2]); rend=F(sys.argv[3]); K=4
while r<rend:
    lo=F(0); best=None
    # try geometric candidates from large to small, take first feasible
    cands=[F(x).limit_denominator(10000) for x in (r*0.6, r*0.45, r*0.33, r*0.25, r*0.18, r*0.13, r*0.09, r*0.06, r*0.04, r*0.025, r*0.015)]
    for h in cands:
        h=min(h,rend-r)
        V,c,E,D=build(r,h,K,n0); z,info=solve_exact(V,c,E,D,len(UNK))
        if z:
            pickle.dump(dict(ra=r,h=h,K=K,n0=n0,unk=UNK,z=z),open(f'uc_{float(r):.5f}_{float(r+h):.5f}_{n0}.pkl','wb'))
            print(f'OK [{float(r):.4f},{float(r+h):.4f}] {info}',flush=True); r=r+h; best=h; break
        else: print(f'  fail h={float(h):.4f}',flush=True)
    if best is None: print('STUCK',float(r)); break
print('done',float(r))
