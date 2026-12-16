"""Quadratic certificate psi=r^-m P_ab(i,j); P00(0,0)=0, P11(n,n)=0 imposed (so polynomial formula valid everywhere).
Work in x=i/n,y=j/n coordinates. Print LP solution."""
import chain, numpy as np
from scipy.optimize import linprog
from qgrid import q as qexact
mons=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
hubs=[(0,0),(1,0),(0,1),(1,1)]
def setup(n,r):
    T=chain.transitions(n)
    var={(h,mn):k for k,(h,mn) in enumerate([(h,mn) for h in hubs for mn in mons])}; nv=len(var)
    def P(s):  # feature vector of P_{ab}(i,j) (no r^-m)
        i,j,a,b=s; v=np.zeros(nv); x,y=i/n,j/n
        if s in ((0,0,0,0),(n,n,1,1)): return v
        for mn in mons: v[var[((a,b),mn)]]=x**mn[0]*y**mn[1]
        return v
    rows=[];rhs=[]
    for s,l in T.items():
        i,j,a,b=s; D=(n*a-i)+(n*b-j); row=np.zeros(nv)
        for t,c0,c1 in l:
            if c1: row+=c1*(r*P(s)-P(t))
            if c0: row+=c0*(P(s)-r*P(t))
        rows.append(-row); rhs.append(-D)
    Aeq=np.array([P((0,0,0,0)),P((n,n,1,1))]); beq=np.zeros(2)
    # symmetry: P_ab(x,y)=P_ba(y,x)
    sw={(1,0):(0,1),(0,1):(1,0),(2,0):(0,2),(0,2):(2,0),(1,1):(1,1),(0,0):(0,0)}
    E=[]
    for h in hubs:
        for mn in mons:
            h2=(h[1],h[0]); m2=sw[mn]; k1=var[(h,mn)]; k2=var[(h2,m2)]
            if k1<k2: e=np.zeros(nv); e[k1]=1; e[k2]=-1; E.append(e)
    Aeq=np.vstack(E); beq=np.zeros(len(Aeq))
    c=n/r*(P((1,0,0,0))+P((0,1,0,0)))+1/r*(P((0,0,1,0))+P((0,0,0,1)))
    return np.array(rows),np.array(rhs),Aeq,beq,c,var
def solve(n,r):
    A,b,Aeq,beq,c,var=setup(n,r)
    res=linprog(c,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=[(None,None)]*len(c),method='highs')
    return res,var
if __name__=="__main__":
    r=2.0
    for n in [10,20,40]:
        res,var=solve(n,r); qc,qh=qexact(n,r)
        print(f"n={n} status {res.status} bound {res.fun:.4e} true {2*n*qc+2*qh:.4e}")
        for h in hubs:
            print('   ',h,' '.join(f"{res.x[var[(h,mn)]]:+.4e}" for mn in mons))
