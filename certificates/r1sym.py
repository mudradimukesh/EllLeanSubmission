from cert2 import *
eqs=[]
for h in CONF:
    p=sp.Poly(RES[h].subs(r,1),x,y)
    eqs+= [c for c in p.coeffs()]
eqs.append(FIXC)
sol=sp.solve(eqs,names,dict=True)
print(len(sol))
s=sol[0]
for k in names:
    print(k,'=',sp.factor(s.get(k,k)))
import pickle; pickle.dump({str(k):str(v) for k,v in s.items()},open('r1sym.pkl','wb'))
