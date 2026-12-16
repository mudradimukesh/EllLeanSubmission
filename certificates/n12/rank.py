from cert2 import *
rows=[];consts=[];labels=[]
for h in CONF:
    p=sp.Poly(RES[h],x,y)
    for mon in sorted(set(m for m,_ in p.terms())):
        c=p.coeff_monomial(x**mon[0]*y**mon[1])
        if h==(0,0) and mon[0]<mon[1]: continue
        if h==(1,1) and mon[0]<mon[1]: continue
        rows.append([sp.expand(c).coeff(t) for t in names]); consts.append(sp.expand(c).subs({t:0 for t in names})); labels.append((h,mon))
M=sp.Matrix(rows); cvec=sp.Matrix(consts)
print('shape',M.shape)
Mn=M.subs({n:20,r:sp.Rational(3,2)})
print('rank at n=20,r=3/2:',Mn.rank(), ' rank at r=1:',M.subs({n:20,r:1}).rank())
aug=Mn.row_join(cvec.subs({n:20,r:sp.Rational(3,2)}))
print('augmented rank',aug.rank())
import pickle; pickle.dump((labels,str(M),str(cvec)),open('rank.pkl','wb'))
