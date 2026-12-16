"""Generic exact-certificate LP: find rational z with  v_k.z + c_k >= 0 (all k),  e_j.z + d_j = 0 (all j),
handling implicit equalities. Returns z (Fractions) or None."""
import numpy as np, sympy as sp
from fractions import Fraction as F
from scipy.optimize import linprog
def rat(v,den=10**10): return [F(float(x)).limit_denominator(den) for x in v]
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def _lp(V,c,E,d,nz,mode,cap,eqrows=()):
    m=len(V)
    def fl(row,cc):
        mx=max([abs(x) for x in row]+[abs(cc),F(1,10**30)])
        k=max(0,int(mx).bit_length()-60) if mx>1 else 0
        sc=F(1,2**k) if k>0 else F(1)
        return [float(x*sc) for x in row], float(cc*sc)
    tmp=[fl(row,cc) for row,cc in zip(V,c)]
    Vf=np.array([t[0] for t in tmp]); cf=np.array([t[1] for t in tmp])
    # column scaling for conditioning
    if Vf.size:
        cs=np.abs(Vf).max(0); cs[cs==0]=1.0
        Vf=Vf/cs
        # row re-normalisation after column scaling
        rs=np.abs(Vf).max(1); rs[rs==0]=1.0; Vf=Vf/rs[:,None]; cf=cf/rs
    else: cs=np.ones(nz)
    E=[[float(x)/cs[i] for i,x in enumerate(row)] for row in E] if E else E
    norms=np.maximum(np.abs(Vf).sum(1),1e-300)
    Aeq=[[float(x) for x in row] for row in E]; beq=[-float(x) for x in d]
    for k in eqrows: Aeq.append(list(Vf[k])); beq.append(-cf[k])
    ineq=[k for k in range(m) if k not in set(eqrows)]
    if mode=='t':   # max t: V z + c >= t*norm
        A=[list(-Vf[k])+[norms[k]] for k in ineq]; b=[cf[k] for k in ineq]
        Aeq2=[row+[0.0] for row in Aeq] if Aeq else None
        res=linprog([0.0]*nz+[-1.0],A_ub=np.array(A),b_ub=np.array(b),A_eq=np.array(Aeq2) if Aeq2 else None,
                    b_eq=np.array(beq) if Aeq2 else None,bounds=[(None,None)]*nz+[(0,cap)],method='highs')
        if res.status==0: res.x[:nz]=res.x[:nz]/cs
        return res
    else:  # max sum min(slack_k/norm, cap): slack vars u_k <= cap, V z + c >= u*norm   (sparse)
        import scipy.sparse as sps
        K=len(ineq)
        Vin=sps.csr_matrix(-Vf[ineq]); Dg=sps.diags(norms[ineq])
        A=sps.hstack([Vin,Dg]).tocsr()
        Aeq2=sps.hstack([sps.csr_matrix(np.array(Aeq)),sps.csr_matrix((len(Aeq),K))]).tocsr() if Aeq else None
        res=linprog(np.r_[np.zeros(nz),-np.ones(K)],A_ub=A,b_ub=np.array([cf[k] for k in ineq]),
                    A_eq=Aeq2,b_eq=np.array(beq) if Aeq else None,
                    bounds=[(None,None)]*nz+[(0,cap)]*K,method='highs')
        if res.status==0: res.x[:nz]=res.x[:nz]/cs
        return res,ineq
def solve_exact(V,c,E,d,nz,cap=1e-3,verbose=False):
    keep=[k for k in range(len(V)) if any(x!=0 for x in V[k])]
    if any(c[k]<0 for k in range(len(V)) if k not in set(keep)): return None,'trivially infeasible row'
    V=[V[k] for k in keep]; c=[c[k] for k in keep]
    res=_lp(V,c,E,d,nz,'t',cap)
    if res.status!=0: return None,'infeasible'
    eqrows=[]
    if res.x[-1]<=1e-12:
        r2,ineq=_lp(V,c,E,d,nz,'sum',1e-7)
        if r2.status!=0: return None,'sumlp fail'
        u=r2.x[nz:]
        eqrows=[ineq[i] for i in range(len(ineq)) if u[i]<1e-12]
        res=_lp(V,c,E,d,nz,'t',cap,eqrows)
        if res.status!=0 or res.x[-1]<=1e-13: return None,f'implicit eq handling failed ({len(eqrows)} eq)'
    z=rat(res.x[:nz])
    # exact projection onto equalities
    EQ=[list(row) for row in E]+[list(V[k]) for k in eqrows]; EQc=list(d)+[c[k] for k in eqrows]
    if EQ:
        resid=[dot(row,z)+cc for row,cc in zip(EQ,EQc)]
        if any(x!=0 for x in resid):
            M=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in row] for row in EQ])
            rr=sp.Matrix([sp.Rational(-x.numerator,x.denominator) for x in resid])
            # least-norm exact correction: delta = M^T (M M^T)^+ rr ; use row-reduced independent rows
            _,piv=M.T.rref()
            Mi=M.extract(list(piv),list(range(M.shape[1]))); ri=rr.extract(list(piv),[0])
            delta=Mi.T*(Mi*Mi.T).inv()*ri
            z=[zi+F(int(sp.fraction(di)[0]),int(sp.fraction(di)[1])) for zi,di in zip(z,delta)]
            if any(dot(row,z)+cc!=0 for row,cc in zip(EQ,EQc)): return None,'projection failed (inconsistent eqs)'
    bad=[k for k in range(len(V)) if dot(V[k],z)+c[k]<0]
    if bad: return None,f'exact check failed on {len(bad)} rows'
    return z,f'ok ({len(eqrows)} implicit equalities, slack {res.x[-1]:.2e})'

def solve_exact2(V,c,E,d,nz,cap=1e-3):
    """Eliminate equalities exactly (rational nullspace), then solve reduced problem with solve_exact."""
    import sympy as sp
    if not E: return solve_exact(V,c,E,d,nz,cap)
    M=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in row] for row in E])
    rhs=sp.Matrix([sp.Rational(-x.numerator,x.denominator) for x in d])
    sol,params=M.gauss_jordan_solve(rhs)
    zp=sol.subs({p:0 for p in params})
    N=[sol.diff(p) for p in params]          # columns
    def toF(v): return F(int(sp.fraction(v)[0]),int(sp.fraction(v)[1]))
    zpF=[toF(v) for v in zp]; NF=[[toF(v) for v in col] for col in N]
    k=len(NF)
    V2=[[sum(row[i]*col[i] for i in range(nz) if col[i]!=0) for col in NF] for row in V]
    c2=[cc+sum(row[i]*zpF[i] for i in range(nz) if zpF[i]!=0) for row,cc in zip(V,c)]
    w,info=solve_exact(V2,c2,[],[],k,cap)
    if w is None: return None,'reduced: '+info
    z=[zpF[i]+sum(w[j]*NF[j][i] for j in range(k)) for i in range(nz)]
    assert all(sum(a*b for a,b in zip(row,z))+dd==0 for row,dd in zip(E,d))
    bad=[q for q in range(len(V)) if sum(a*b for a,b in zip(V[q],z))+c[q]<0]
    if bad: return None,f'final check failed {len(bad)}'
    return z,'reduced('+str(k)+' dof) '+info

def solve_exact3(V,c,E,d,nz,cap=1e-3,rounds=6,verbose=False):
    """Iterative: eliminate equalities exactly, detect implicit equalities numerically, add, repeat."""
    import sympy as sp
    keep=[k for k in range(len(V)) if any(x!=0 for x in V[k])]
    if any(c[k]<0 for k in range(len(V)) if k not in set(keep)): return None,'trivially infeasible'
    V=[V[k] for k in keep]; c=[c[k] for k in keep]
    E=list(E); d=list(d); used=set()
    for it in range(rounds):
        # exact elimination
        if E:
            M=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in row] for row in E])
            rhs=sp.Matrix([sp.Rational(-x.numerator,x.denominator) for x in d])
            try: sol,params=M.gauss_jordan_solve(rhs)
            except ValueError: return None,f'equalities inconsistent (round {it})'
            zp=sol.subs({p:0 for p in params}); N=[sol.diff(p) for p in params]
            def toF(v): return F(int(sp.fraction(v)[0]),int(sp.fraction(v)[1]))
            zpF=[toF(v) for v in zp]; NF=[[toF(v) for v in col] for col in N]
        else:
            zpF=[F(0)]*nz; NF=[[F(1) if i==j else F(0) for i in range(nz)] for j in range(nz)]
        k=len(NF)
        V2=[[sum(row[i]*col[i] for i in range(nz) if col[i]!=0) for col in NF] for row in V]
        c2=[cc+sum(row[i]*zpF[i] for i in range(nz) if zpF[i]!=0) for row,cc in zip(V,c)]
        idx=[q for q in range(len(V2)) if any(x!=0 for x in V2[q])]
        if any(c2[q]<0 for q in range(len(V2)) if q not in set(idx)): return None,f'infeasible after elimination (round {it})'
        V3=[V2[q] for q in idx]; c3=[c2[q] for q in idx]
        if k==0: return None,'no freedom left'
        res=_lp(V3,c3,[],[],k,'t',cap)
        if res.status!=0: return None,f'reduced LP infeasible (round {it}, {len(E)} eq)'
        if res.x[-1]>1e-12:
            w=rat(res.x[:k])
            z=[zpF[i]+sum(w[j]*NF[j][i] for j in range(k)) for i in range(nz)]
            bad=[q for q in range(len(V)) if sum(a*b for a,b in zip(V[q],z))+c[q]<0]
            if not bad and all(sum(a*b for a,b in zip(row,z))+dd==0 for row,dd in zip(E,d)):
                return z,f'ok (rounds {it}, {len(E)} eqs, {k} dof, slack {res.x[-1]:.2e})'
            if bad: return None,f'rounding broke {len(bad)} rows'
        r2,ineq=_lp(V3,c3,[],[],k,'sum',1e-7)
        if r2.status!=0: return None,f'sum LP failed round {it}'
        u=r2.x[k:]; new=[idx[ineq[i]] for i in range(len(ineq)) if u[i]<1e-12]
        new=[q for q in new if q not in used]
        if not new: return None,f'no new implicit eqs found (round {it})'
        for q in new: used.add(q); E.append(V[q]); d.append(c[q])
    return None,'rounds exhausted'
