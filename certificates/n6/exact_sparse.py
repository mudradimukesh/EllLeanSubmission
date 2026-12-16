"""Exact feasibility for sparse LPs with integer data: V z + c >= 0 (rows), E z = d.  Detects implicit equalities
numerically, solves max-slack LP, rationalizes, projects exactly onto the equality subspace (python-flint), verifies."""
import numpy as np, scipy.sparse as sps
from scipy.optimize import linprog
from fractions import Fraction as F
from flint import fmpq_mat, fmpq
def _ratv(v,den=10**12): return [F(float(x)).limit_denominator(den) for x in v]
def solve(V,c,E,d,nz,cap=1e-6,verbose=False):
    """V: sparse int (m x nz); c: int array; E: sparse int (p x nz) or None; d: int array."""
    V=sps.csr_matrix(V); m=V.shape[0]
    keep=np.asarray(abs(V).sum(1)).ravel()>0
    if np.any((~keep)&(np.asarray(c)<0)): return None,'trivially infeasible'
    Vk=V[keep]; ck=np.asarray(c,dtype=float)[keep]; idx=np.nonzero(keep)[0]
    Vf=Vk.astype(float)
    nrm=np.asarray(abs(Vf).sum(1)).ravel()
    cs=np.asarray(abs(Vf).max(0).todense()).ravel(); cs[cs==0]=1.0
    Vs=Vf@sps.diags(1/cs); rs=np.asarray(abs(Vs).max(1).todense()).ravel(); rs[rs==0]=1
    Vs=sps.diags(1/rs)@Vs; cks=ck/rs; nrm=np.asarray(abs(Vs).sum(1)).ravel()
    Ef=(E.astype(float)@sps.diags(1/cs)) if E is not None and E.shape[0] else None
    df=np.asarray(d,dtype=float) if Ef is not None else None
    def tlp(eqmask):
        ineq=~eqmask
        A=sps.hstack([-Vs[ineq],sps.csr_matrix(nrm[ineq][:,None])]).tocsr()
        Ae=[];be=[]
        if Ef is not None: Ae.append(Ef); be.append(df)
        if eqmask.any(): Ae.append(Vs[eqmask]); be.append(-cks[eqmask])
        Aeq=sps.hstack([sps.vstack(Ae),sps.csr_matrix((sum(a.shape[0] for a in Ae),1))]).tocsr() if Ae else None
        return linprog(np.r_[np.zeros(nz),-1.0],A_ub=A,b_ub=cks[ineq],A_eq=Aeq,b_eq=np.concatenate(be) if Ae else None,
                       bounds=[(None,None)]*nz+[(0,cap)],method='highs')
    eqmask=np.zeros(Vs.shape[0],bool)
    for it in range(5):
        res=tlp(eqmask)
        if res.status!=0: return None,f'LP infeasible (round {it}, {eqmask.sum()} implicit)'
        if res.x[-1]>1e-12: break
        ineq=np.nonzero(~eqmask)[0]; K=len(ineq)
        A=sps.hstack([-Vs[ineq],sps.diags(nrm[ineq])]).tocsr()
        Ae=[];be=[]
        if Ef is not None: Ae.append(Ef); be.append(df)
        if eqmask.any(): Ae.append(Vs[eqmask]); be.append(-cks[eqmask])
        Aeq=sps.hstack([sps.vstack(Ae),sps.csr_matrix((sum(a.shape[0] for a in Ae),K))]).tocsr() if Ae else None
        r2=linprog(np.r_[np.zeros(nz),-np.ones(K)],A_ub=A,b_ub=cks[ineq],A_eq=Aeq,b_eq=np.concatenate(be) if Ae else None,
                   bounds=[(None,None)]*nz+[(0,1e-7)]*K,method='highs')
        if r2.status!=0: return None,'sum LP failed'
        u=r2.x[nz:]; new=ineq[u<1e-12]
        if len(new)==0: return None,'no implicit eqs found but slack 0'
        eqmask[new]=True
    else: return None,'rounds exhausted'
    z=_ratv(res.x[:nz]/cs)
    # exact projection
    rowsE=[]; rhsE=[]
    if E is not None and E.shape[0]:
        Ec=sps.csr_matrix(E)
        for i in range(Ec.shape[0]):
            rowsE.append({int(j):int(v) for j,v in zip(Ec.indices[Ec.indptr[i]:Ec.indptr[i+1]],Ec.data[Ec.indptr[i]:Ec.indptr[i+1]])}); rhsE.append(F(int(d[i])))
    Vc=sps.csr_matrix(Vk)
    for k in np.nonzero(eqmask)[0]:
        rowsE.append({int(j):int(v) for j,v in zip(Vc.indices[Vc.indptr[k]:Vc.indptr[k+1]],Vc.data[Vc.indptr[k]:Vc.indptr[k+1]])}); rhsE.append(F(-int(ck[k])))
    if rowsE:
        resid=[rh-sum(v*z[j] for j,v in r.items()) for r,rh in zip(rowsE,rhsE)]
        if any(x!=0 for x in resid):
            cols=sorted(set(j for r in rowsE for j in r))
            ci={j:t for t,j in enumerate(cols)}
            M=fmpq_mat(len(rowsE),len(cols))
            for i,r in enumerate(rowsE):
                for j,v in r.items(): M[i,ci[j]]=v
            # pick independent rows/cols via rref of M (rows) and M^T
            Rm,rank=M.rref()
            # pivot columns
            piv=[]; row=0
            for col in range(len(cols)):
                if row<rank and Rm[row,col]!=0: piv.append(col); row+=1
            Mt=M.transpose(); Rt,rk2=Mt.rref(); prow=[]; rr=0
            for col in range(len(rowsE)):
                if rr<rk2 and Rt[rr,col]!=0: prow.append(col); rr+=1
            Msub=fmpq_mat(len(prow),len(piv))
            for a,i in enumerate(prow):
                for b,jc in enumerate(piv): Msub[a,b]=M[i,jc]
            rv=fmpq_mat(len(prow),1)
            for a,i in enumerate(prow): rv[a,0]=fmpq(resid[i].numerator,resid[i].denominator)
            sol=Msub.solve(rv)
            for b,jc in enumerate(piv):
                q=sol[b,0]; z[cols[jc]]+=F(int(q.p),int(q.q))
            if any(rh-sum(v*z[j] for j,v in r.items())!=0 for r,rh in zip(rowsE,rhsE)): return None,'projection inconsistent'
    # verify all rows exactly
    Vc=sps.csr_matrix(V)
    for i in range(m):
        val=F(int(c[i]))+sum(int(v)*z[int(j)] for j,v in zip(Vc.indices[Vc.indptr[i]:Vc.indptr[i+1]],Vc.data[Vc.indptr[i]:Vc.indptr[i+1]]))
        if val<0: return None,f'exact check failed at row {i}'
    return z,f'ok ({eqmask.sum()} implicit eqs, slack {res.x[-1]:.2e})'
