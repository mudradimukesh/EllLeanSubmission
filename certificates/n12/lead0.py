from cert2 import *
e=sp.Symbol('e')
phi={s:sp.Symbol('p_'+str(s)) for s in names}
R0={}
for h in CONF:
    R=RES[h].subs({s:phi[s]*e for s in names}).subs(n,1/e)
    R=sp.expand(R*e)            # R/n
    R0[h]=sp.expand(sp.limit(R,e,0)) if False else sp.expand(R.subs(e,0))
    print(h, 'ok')
import pickle; pickle.dump({h:str(R0[h]) for h in CONF},open('R0.pkl','wb'))
for h in CONF: print(h, R0[h].subs({x:0,y:0}))
