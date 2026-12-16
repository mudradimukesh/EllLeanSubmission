"""Per-n all-r certificates with a FREE table ansatz: psi(s) = r^{-m} P_s, P_s arbitrary per lumped state (A/B symmetric),
pieces in r: first (anchored at the exact r=1 solution P1 = D/(n(n+3))), mid (P affine in r), inf (P = s t1 + s^2 t2 + s^3 t3, s=1/r).
Residual (chain units) at state s: sum_up c1 (r P_s - P_t) + sum_down c0 (P_s - r P_t) - D_s."""
DEBUG=False
import chain, numpy as np, sys, time, pickle
from fractions import Fraction as F
from scipy.optimize import linprog
import scipy.sparse as sps
from exactlp import solve_exact3
def setup(n):
    T=chain.transitions(n)
    states=[s for s in T]+[(0,0,0,0),(n,n,1,1)]
    # symmetric lumping: canonical rep with (i,a) <= (j,b) lexicographically on swap
    def canon(s): i,j,a,b=s; return min((i,j,a,b),(j,i,b,a))
    reps=sorted(set(canon(s) for s in states)); idx={s:k for k,s in enumerate(reps)}
    ext=idx[(0,0,0,0)]; fix=idx[(n,n,1,1)]
    S=len(reps); A=sps.lil_matrix((len(T),S),dtype=np.int64); B=sps.lil_matrix((len(T),S),dtype=np.int64); a0=np.zeros(len(T),dtype=np.int64)
    rows=[]
    for k,(s,l) in enumerate(T.items()):
        i,j,a,b=s; a0[k]=-((n*a-i)+(n*b-j)); cs=idx[canon(s)]
        for t,c0,c1 in l:
            ct=idx[canon(t)]
            if c1: B[k,cs]+=c1; A[k,ct]-=c1
            if c0: A[k,cs]+=c0; B[k,ct]-=c0
        rows.append(s)
    return reps,idx,ext,fix,A.tocsr(),B.tocsr(),a0,rows

def ratv(v,den=10**12): return [F(float(z)).limit_denominator(den) for z in v]
def lp_slack(Aub,bub,Aeq,beq,c_obj_rows,nz,cap=1e-6):
    """maximize t s.t. Aub z + t*rownorm <= bub (sparse), Aeq z = beq."""
    nrm=np.asarray(abs(Aub).sum(1)).ravel(); nrm[nrm==0]=1
    A=sps.hstack([Aub,sps.csr_matrix(nrm[:,None])]).tocsr()
    Ae=sps.hstack([Aeq,sps.csr_matrix((Aeq.shape[0],1))]).tocsr() if Aeq is not None else None
    res=linprog(np.r_[np.zeros(nz),-1.0],A_ub=A,b_ub=bub,A_eq=Ae,b_eq=beq,bounds=[(None,None)]*nz+[(0,cap)],method='highs-ipm',options=dict(time_limit=120))
    return res
def certify_table(n,log=print):
    reps,idx,ext,fix,A,B,a0,rows=setup(n); S=len(reps); N=2*n+2; R=A.shape[0]
    Af=A.astype(float); Bf=B.astype(float); a0f=a0.astype(float)
    P1=[F((n*a-i)+(n*b-j),n*(n+3)) for (i,j,a,b) in reps]
    P1f=np.array([float(x) for x in P1])
    c1=idx[(0,1,0,0)] if (0,1,0,0) in idx else idx[(1,0,0,0)]; h1=idx[(0,0,0,1)] if (0,0,0,1) in idx else idx[(0,0,1,0)]
    objv=np.zeros(S); objv[c1]+=2*n; objv[h1]+=2
    E1=sps.csr_matrix(([1.0],([0],[ext])),shape=(1,S))
    # exact check helpers
    pass
    def exact_rows(M,vec):  # M sparse int, vec list of Fractions -> list of Fractions
        Mc=M.tocoo(); out=[F(0)]*M.shape[0]
        for i_,j_,v_ in zip(Mc.row,Mc.col,Mc.data): out[i_]+=int(v_)*vec[j_]
        return out
    cert=[]
    def anch(ua,ub):
        ua_f,ub_f=float(ua),float(ub); hf=ub_f-ua_f; AB=Af+Bf
        BP1=Bf@P1f
        blocks=[];rhs=[]
        for w0,w1,w2 in ((1,0,0),(1,hf/2,0),(1,hf,hf*hf)):
            # d0=c0+c1 ua+c2 ua^2, d1=c1+2 c2 ua, d2=c2 ; c0=B P1+(A+B)phi, c1=B phi+(A+B)psi, c2=B psi
            cphi=w0*(AB+ua_f*Bf)+w1*Bf; cpsi=w0*(ua_f*AB+ua_f**2*Bf)+w1*(AB+2*ua_f*Bf)+w2*Bf
            blocks.append(sps.hstack([-cphi,-cpsi])); rhs.append(w0*BP1)
        fixrows=sps.vstack([sps.hstack([sps.csr_matrix(([-1.0],([0],[fix])),shape=(1,S)),sps.csr_matrix(([-uu],([0],[fix])),shape=(1,S))]) for uu in (ua_f,ub_f)])
        objrows=sps.vstack([sps.hstack([sps.csr_matrix(objv[None,:]),sps.csr_matrix(uu*objv[None,:])]) for uu in (ua_f,ub_f)])
        Aub=sps.vstack(blocks+[fixrows,objrows]).tocsr(); bub=np.concatenate(rhs+[[-1e-12,-1e-12],[-1e-9,-1e-9]])
        Aeq=sps.vstack([sps.hstack([E1,sps.csr_matrix((1,S))]),sps.hstack([sps.csr_matrix((1,S)),E1])]).tocsr()
        res=lp_slack(Aub,bub,Aeq,np.zeros(2),None,2*S)
        if res.status!=0 or res.x[-1]<=0: return None
        phi=ratv(res.x[:S]); psi=ratv(res.x[S:2*S]); phi[ext]=F(0); psi[ext]=F(0)
        UA,UB=F(ua),F(ub); H=UB-UA
        for uu in (UA,UB):
            v=[a+uu*b for a,b in zip(phi,psi)]
            if not (v[fix]>=0 and 2*n*v[c1]+2*v[h1]<0): return None
        BP1e=exact_rows(B,P1); Aphi=exact_rows(A,phi); Bphi=exact_rows(B,phi); Apsi=exact_rows(A,psi); Bpsi=exact_rows(B,psi)
        for k in range(R):
            c0_=BP1e[k]+Aphi[k]+Bphi[k]; c1_=Bphi[k]+Apsi[k]+Bpsi[k]; c2_=Bpsi[k]
            d0=c0_+c1_*UA+c2_*UA*UA; d1=c1_+2*c2_*UA; d2=c2_
            if d0<0 or d0+H/2*d1<0 or d0+H*d1+H*H*d2<0: return None
        return phi,psi
    def mid(ra,rb):
        raf,rbf=float(ra),float(rb); hf=rbf-raf
        # P(r)=Pa+(r-ra)Pp ; R(r)=A P + a0 + r B P  -> c0=A Pa+a0+ra B Pa, c1= A Pp + B Pa + ra B Pp, c2=B Pp
        blocks=[];rhs=[]
        for w1,w2 in ((0,0),(hf/2,0),(hf,hf*hf)):
            ca=(Af+raf*Bf)+w1*Bf; cp=w1*(Af+raf*Bf)+w2*Bf
            blocks.append(sps.hstack([-ca,-cp])); rhs.append(a0f)
        fixrows=sps.vstack([sps.hstack([sps.csr_matrix(([-1.0],([0],[fix])),shape=(1,S)),sps.csr_matrix(([-hh],([0],[fix])),shape=(1,S))]) for hh in (0,hf)])
        objrows=sps.vstack([sps.hstack([sps.csr_matrix(objv[None,:]),sps.csr_matrix(hh*objv[None,:])]) for hh in (0,hf)])
        Aub=sps.vstack(blocks+[fixrows,objrows]).tocsr(); bub=np.concatenate(rhs+[[-1e-12,-1e-12],[-1e-9,-1e-9]])
        Aeq=sps.vstack([sps.hstack([E1,sps.csr_matrix((1,S))]),sps.hstack([sps.csr_matrix((1,S)),E1])]).tocsr()
        res=lp_slack(Aub,bub,Aeq,np.zeros(2),None,2*S)
        if res.status!=0 or res.x[-1]<=0: return None
        Pa=ratv(res.x[:S]); Pp=ratv(res.x[S:2*S]); Pa[ext]=F(0); Pp[ext]=F(0)
        RA,RB=F(ra),F(rb); H=RB-RA
        for hh in (F(0),H):
            v=[a+hh*b for a,b in zip(Pa,Pp)]
            if not (v[fix]>=0 and 2*n*v[c1]+2*v[h1]<0): return None
        APa=exact_rows(A,Pa); BPa=exact_rows(B,Pa); APp=exact_rows(A,Pp); BPp=exact_rows(B,Pp)
        for k in range(R):
            c0_=APa[k]+int(a0[k])+RA*BPa[k]; c1_=APp[k]+BPa[k]+RA*BPp[k]; c2_=BPp[k]
            if c0_<0 or c0_+H/2*c1_<0 or c0_+H*c1_+H*H*c2_<0: return None
        return Pa,Pp

    def infp(Rr):
        import exact_sparse
        Ri=int(Rr); S3=3*S
        Ai=A.astype(np.int64); Bi=B.astype(np.int64); Z=sps.csr_matrix((R,S),dtype=np.int64)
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
        BIG=10**4
        blocks.append(row([(S+j,-BIG*Ri*objI[j]) for j in range(S) if objI[j]])); cc.append(np.array([-1]))
        blocks.append(row([(S+j,-BIG*Ri*objI[j]) for j in range(S) if objI[j]]+[(2*S+j,-BIG*objI[j]) for j in range(S) if objI[j]])); cc.append(np.array([-1]))
        V=sps.vstack(blocks).tocsr(); c=np.concatenate(cc)
        E=sps.vstack([row([(j,objI[j]) for j in range(S) if objI[j]])]+[row([(q*S+ext,1)]) for q in range(3)]).tocsr(); d=np.zeros(4,dtype=np.int64)
        z,info=exact_sparse.solve(V,c,E,d,S3)
        if DEBUG: print('inf',Ri,info)
        if z is None: return None
        return [z[q*S:(q+1)*S] for q in range(3)]
    t0=time.time()
    # first: anchored from 0
    u1=None
    for k in (16,8,4,2,1):
        r_=anch(F(0),F(k,N))
        if r_: u1=F(k,N); cert.append(('anch',F(1),1+u1,r_[0],r_[1])); break
    if u1 is None: log(f'n={n}: first FAILED'); return None
    ra=1+u1; h=u1
    while True:
        if ra>=3:
            Rr=F(int(ra)); t_=infp(Rr)
            if t_: cert.append(('inf',Rr,None,t_,None)); break
        if ra>10**4: log(f'n={n}: no inf piece'); return None
        done=False
        for hh in (h*F(3,2),h,h/2,h/4,h/8,h/16):
            hh=F(hh).limit_denominator(10**4)
            r_=anch(ra-1,ra-1+hh) if ra<F(11,10) else mid(ra,ra+hh)
            if r_: cert.append(('anch' if ra<F(11,10) else 'mid',ra,ra+hh,r_[0],r_[1])); ra=ra+hh; h=hh; done=True; break
        if not done: log(f'n={n}: stuck at {float(ra)}'); return None
    log(f'n={n}: CERTIFIED all r>1 with {len(cert)} pieces in {time.time()-t0:.1f}s; S={S}')
    return dict(n=n,reps=reps,cert=cert)
if __name__=="__main__":
    for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
        out=certify_table(n)
        if out: pickle.dump(out,open(f'tcert_n{n}.pkl','wb'))
