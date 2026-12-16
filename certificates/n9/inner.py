from cert2 import *
import pickle
e=sp.Symbol('e'); I,J=sp.symbols('I J')
phi={s:sp.Symbol('p_'+str(s)) for s in names}
chi={s:sp.Symbol('q_'+str(s)) for s in names}
INNER={}
for h in CONF:
    R=RES[h].subs({s:phi[s]*e+chi[s]*e**2 for s in names}).subs({x:I*e,y:J*e}).subs(n,1/e)
    R=sp.expand(R)
    # find lowest power of e
    R=sp.expand(R*e**4)
    P=sp.Poly(R,e)
    low=min(m[0] for m in P.monoms())
    c=sp.expand(P.coeff_monomial(e**low))
    INNER[h]=(low-4,c)
    print(h,'lowest power e^',low-4, ':', c)
pickle.dump({h:(INNER[h][0],str(INNER[h][1])) for h in CONF},open('inner.pkl','wb'))
