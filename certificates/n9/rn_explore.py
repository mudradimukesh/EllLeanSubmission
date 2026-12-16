import pickle
from flint import fmpz_poly, fmpq_poly
from math import gcd
from sympy import factorint
R=pickle.load(open('Rpolys.pkl','rb'))
out={}
for n in sorted(R):
    ct,cr=R[n]
    p=fmpq_poly([c for c in cr])
    d=p.denom(); p=p*d
    z=fmpz_poly([int(p[k].p) for k in range(p.degree()+1)])
    k=0
    while True:
        q,rem=divmod(z,fmpz_poly([1,1]))
        if rem!=0: break
        z=q;k+=1
    c=[int(z[i]) for i in range(z.degree()+1)]
    g=0
    for x in c: g=gcd(g,x)
    c=[x//g for x in c]
    out[n]=c
    print(n,'(r+1)^',k,'deg',len(c)-1,'allpos',all(x>0 for x in c),'neg',sum(x<0 for x in c))
    print('   low',c[:3],' lowfac',factorint(c[0]))
    print('   high',c[-3:],' highfac',factorint(c[-1]))
pickle.dump(out,open('Rr_norm.pkl','wb'))
