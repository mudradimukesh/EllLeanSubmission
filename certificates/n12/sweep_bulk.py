import sys, time, pickle
from fractions import Fraction as F
from unif2 import build, UNK
from exactlp import solve_exact
n0=int(sys.argv[1]); r=F(sys.argv[2]); rend=F(sys.argv[3]); h=F(sys.argv[4]); K=int(sys.argv[5]) if len(sys.argv)>5 else 4
pieces=[]
while r<rend:
    h=min(h,rend-r)
    V,c,E,D=build(r,h,K,n0); z,info=solve_exact(V,c,E,D,len(UNK))
    if z:
        pickle.dump(dict(ra=r,h=h,K=K,n0=n0,unk=UNK,z=z),open(f'uc_{float(r):.5f}_{float(r+h):.5f}_{n0}.pkl','wb'))
        print(f'OK [{float(r):.4f},{float(r+h):.4f}] {info}',flush=True); pieces.append((r,r+h)); r=r+h; h=F(h*3/2).limit_denominator(1000)
    else:
        print(f'fail [{float(r):.4f},{float(r+h):.4f}] {info}',flush=True); h=h/2
        if h<F(1,10**4): print('STUCK'); break
print('covered',float(pieces[0][0]) if pieces else None,'to',float(r))
