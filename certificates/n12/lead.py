from cert2 import *
e=sp.Symbol('e')  # e = 1/n
phi={s:sp.Symbol('p_'+str(s)) for s in names}
chi={s:sp.Symbol('q_'+str(s)) for s in names}
sub={s:phi[s]*e+chi[s]*e**2 for s in names}
OUT={}
for h in CONF:
    R=sp.expand(sp.expand(RES[h].subs(sub)).subs(n,1/e)*e**2)   # multiply by e^2 (i.e. divide by n^2)
    P=sp.Poly(R,e)
    OUT[h]=P
    print('=== hub',h,'powers of e:',sorted(set(d[0] for d in P.monoms()))[:6])
    for k in range(0,2):
        cf=P.coeff_monomial(e**k)
        print('  e^',k,':',sp.factor(sp.expand(cf)))
import pickle; pickle.dump({h:str(OUT[h].as_expr()) for h in CONF},open('lead.pkl','wb'))
