from cert2 import *
import pickle
e=sp.Symbol('e'); I,J=sp.symbols('I J')
phi={s:sp.Symbol('p_'+str(s)) for s in names}
chi={s:sp.Symbol('q_'+str(s)) for s in names}
pb0=1/(2*r-1)
fixd={phi[sp.Symbol('b0')]:pb0, phi[sp.Symbol('a1')]:-pb0}
INNER={}
for h,order in [((0,0),1),((1,0),0),((1,1),0)]:
    R=RES[h].subs({s:phi[s]*e+chi[s]*e**2 for s in names}).subs(fixd).subs({x:I*e,y:J*e}).subs(n,1/e)
    R=sp.expand(sp.expand(R)*e**4)
    P=sp.Poly(R,e)
    pw=sorted(set(m[0]-4 for m in P.monoms()))
    print(h,'powers',pw[:4])
    for k in pw[:2]:
        c=sp.factor(sp.expand(P.coeff_monomial(e**(k+4))))
        print('   e^',k,':',c)
        INNER[(h,k)]=str(c)
pickle.dump(INNER,open('inner2.pkl','wb'))
