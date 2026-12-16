from cert2 import *
th1={sp.Symbol('a1'):-1/(n+3),sp.Symbol('b0'):1/(n+3),sp.Symbol('b1'):-1/(n+3),sp.Symbol('b2'):-1/(n+3),sp.Symbol('c0'):2/(n+3),sp.Symbol('c1'):-1/(n+3)}
for k in names: th1.setdefault(k,0)
u=sp.Symbol('u')
prime={k:sp.Symbol('d_'+str(k)) for k in names}
sub={k:th1[k]+u*prime[k] for k in names}
eqs=[]
for h in CONF:
    R=sp.expand(RES[h].subs(sub).subs(r,1+u))
    R1=sp.expand(sp.diff(R,u).subs(u,0))   # first-order residual
    eqs+=sp.Poly(R1,x,y).coeffs()
    print(h,'R at u=0 :',sp.simplify(R.subs(u,0)))
eqs.append(sp.expand(FIXC.subs({k:prime[k] for k in names})))
sol=sp.solve(eqs,list(prime.values()),dict=True)
print('solutions:',len(sol))
if sol:
    for k,v in sol[0].items(): print(k,'=',sp.factor(v))
    objp=sp.factor(sp.expand(OBJ.subs(r,1)).subs({kk:sol[0].get(prime[kk],prime[kk]) for kk in names}))
    print('first-order bound slope obj.theta\' =',objp)
