"""Rebuild the tail-piece LP of tablecert for (n,R), and re-rationalise its exact solution on a 2^-k grid while
keeping every equality and every tight inequality exact."""
import sys, numpy as np, scipy.sparse as sps
from fractions import Fraction as F
import flint
sys.path.insert(0,'/home/claude/ell')
import tablecert

def build_inf(n,Ri):
    reps,idx,ext,fix,A,B,a0,rows=tablecert.setup(n); S=len(reps); R=A.shape[0]
    c1=idx[(0,1,0,0)] if (0,1,0,0) in idx else idx[(1,0,0,0)]; h1=idx[(0,0,0,1)] if (0,0,0,1) in idx else idx[(0,0,1,0)]
    objv=np.zeros(S); objv[c1]+=2*n; objv[h1]+=2
    S3=3*S; Ai=A.astype(np.int64); Bi=B.astype(np.int64); Z=sps.csr_matrix((R,S),dtype=np.int64)
    C=[sps.hstack([Bi,Z,Z]),sps.hstack([Ai,Bi,Z]),sps.hstack([Z,Ai,Bi]),sps.hstack([Z,Z,Ai])]
    W=[[3*Ri**3,0,0,0],[3*Ri**3,Ri**2,0,0],[3*Ri**3,2*Ri**2,Ri,0],[3*Ri**3,3*Ri**2,3*Ri,3]]
    blocks=[];cc=[]
    for w in W:
        blocks.append(w[0]*C[0]+w[1]*C[1]+w[2]*C[2]+w[3]*C[3]); cc.append(w[0]*a0)
    def row(entries):
        cols=[e_[0] for e_ in entries]; vals=[e_[1] for e_ in entries]
        return sps.csr_matrix((vals,([0]*len(cols),cols)),shape=(1,S3),dtype=np.int64)
    for w in ([2*Ri**2,0,0],[2*Ri**2,Ri,0],[2*Ri**2,2*Ri,2]):
        blocks.append(row([(q*S+fix,w[q]) for q in range(3) if w[q]])); cc.append(np.array([0]))
    objI=[int(x) for x in objv]
    V=sps.vstack(blocks).tocsr(); c=np.concatenate(cc)
    E=sps.vstack([row([(j,objI[j]) for j in range(S) if objI[j]])]+[row([(q*S+ext,1)]) for q in range(3)]).tocsr()
    d=np.zeros(4,dtype=np.int64)
    return V,c,E,d,S

def reround(V,c,E,d,z,bits=(40,56,72,96,128)):
    V=V.tocsr(); m=V.shape[0]
    def rowval(i,zz):
        s=F(int(c[i]))
        for k in range(V.indptr[i],V.indptr[i+1]): s+=int(V.data[k])*zz[V.indices[k]]
        return s
    tight=[i for i in range(m) if rowval(i,z)==0 and V.indptr[i+1]>V.indptr[i]]
    Erows=[]
    E=E.tocsr()
    for i in range(E.shape[0]): Erows.append(({E.indices[k]:F(int(E.data[k])) for k in range(E.indptr[i],E.indptr[i+1])},F(int(d[i]))))
    for i in tight: Erows.append(({V.indices[k]:F(int(V.data[k])) for k in range(V.indptr[i],V.indptr[i+1])},F(-int(c[i]))))
    nz=len(z)
    M=flint.fmpq_mat(len(Erows),nz)
    for r,(rw,_) in enumerate(Erows):
        for j,v in rw.items(): M[r,j]=flint.fmpq(v.numerator,v.denominator)
    Rr,rank=M.rref(); piv=[]; r=0
    for col in range(nz):
        if r<rank and Rr[r,col]!=0: piv.append(col); r+=1
    free=[j for j in range(nz) if j not in set(piv)]
    print('  tight',len(tight),'rank',rank,flush=True)
    for b in bits:
        z2=list(z)
        for j in free: z2[j]=F(round(z[j]*2**b),2**b)
        # solve for pivots: sum_piv a z = rhs - sum_free a z
        A=flint.fmpq_mat(len(Erows),len(piv)+1)
        pidx={j:t for t,j in enumerate(piv)}
        for rr,(rw,rhs) in enumerate(Erows):
            acc=rhs
            for j,v in rw.items():
                if j in pidx: A[rr,pidx[j]]=flint.fmpq(v.numerator,v.denominator)
                else: acc-=v*z2[j]
            A[rr,len(piv)]=flint.fmpq(acc.numerator,acc.denominator)
        Rb,rk=A.rref()
        ok=True; sol={}
        for rr in range(rk):
            col=next(k for k in range(len(piv)+1) if Rb[rr,k]!=0)
            if col==len(piv): ok=False; break
            v=Rb[rr,len(piv)]; sol[piv[col]]=F(int(v.p),int(v.q))
        if not ok: print('  inconsistent',b); continue
        for j in piv: z2[j]=sol.get(j,F(0))
        bad=sum(1 for i in range(m) if rowval(i,z2)<0)
        eqok=all(sum(v*z2[j] for j,v in rw.items())==rhs for rw,rhs in Erows)
        print('  bits',b,'violated',bad,'eq',eqok,flush=True)
        if bad==0 and eqok: return z2
    return None
