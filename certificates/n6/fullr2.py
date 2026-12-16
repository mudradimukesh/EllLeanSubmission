"""Memory/time-efficient integer version of the per-n all-r certification.  Same certificate as fullr.py.
State residual (times n^2):  n^2 R_s(r) = A_s.th + a0_s + r * B_s.th,  A,B int64, a0 = -n^2 D."""
import chain, numpy as np, sys, time, pickle
from fractions import Fraction as F
from scipy.optimize import linprog
from math import lcm
NV=13
def feats_int(n,i,j,a,b):
    v=np.zeros(NV,dtype=np.int64)
    if (a,b)==(0,0): v[0]=n*(i+j); v[1]=i*i+j*j; v[2]=i*j
    elif (a,b)==(1,0): v[3]=n*n; v[4]=n*i; v[5]=n*j; v[6]=i*i; v[7]=i*j; v[8]=j*j
    elif (a,b)==(0,1): v[3]=n*n; v[4]=n*j; v[5]=n*i; v[6]=j*j; v[7]=i*j; v[8]=i*i
    else: v[9]=n*n; v[10]=n*(i+j); v[11]=i*i+j*j; v[12]=i*j
    return v
def build(n):
    T=chain.transitions(n); S=len(T)
    A=np.zeros((S,NV),dtype=np.int64); B=np.zeros((S,NV),dtype=np.int64); a0=np.zeros(S,dtype=np.int64)
    for k,(s,l) in enumerate(T.items()):
        i,j,a,b=s; fs=feats_int(n,*s); a0[k]=-n*n*((n*a-i)+(n*b-j))
        for t,c0,c1 in l:
            ft=feats_int(n,*t)
            if c1: B[k]+=c1*fs; A[k]-=c1*ft
            if c0: A[k]+=c0*fs; B[k]-=c0*ft
    st=[feats_int(n,1,0,0,0),feats_int(n,0,1,0,0),feats_int(n,0,0,1,0),feats_int(n,0,0,0,1)]
    obj=n*st[0]+n*st[1]+st[2]+st[3]
    fix=feats_int(n,n,n,1,1)
    return A,B,a0,obj,fix
def O(M): return M.astype(object)
def exactdot(M,th):  # M int array (S,NV) or (NV,), th list of Fractions -> exact Fractions
    L=1
    for t in th: L=lcm(L,t.denominator)
    ti=np.array([int(t*L) for t in th],dtype=object)
    return O(M).dot(ti), L
def rat(v,den=10**9): return [F(float(z)).limit_denominator(den) for z in v]
def lp(Aub,bub,c,nz,cap=None,Aeq=None,beq=None):
    bnds=[(None,None)]*nz+([(0,cap)] if cap is not None else [])
    return linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=bnds,method='highs')
def theta1(n):
    t=[F(0)]*NV; d=F(1,n+3)
    t[0]=-d; t[3]=d; t[4]=-d; t[5]=-d; t[9]=2*d; t[10]=-d
    return t
def first_piece(n,A,B,a0,obj,fix,th1,u1):
    Af=A.astype(float); Bf=B.astype(float); S=len(a0)
    Bth1=np.array([float(x) for x in exactdot(B,th1)[0]])/1.0
    _,L1=exactdot(B,th1)
    Bth1=np.array([float(F(int(x),L1)) for x in exactdot(B,th1)[0]])
    lin0=Af+Bf; sc=1.0/np.maximum(np.abs(lin0).sum(1),1)
    rowsA=[];rowsb=[]
    for u in (0.0,u1):
        M=-(lin0+u*Bf)*sc[:,None]; rowsA.append(np.hstack([M,np.ones((S,1))])); rowsb.append(Bth1*sc)
    Aub=np.vstack(rowsA+[np.hstack([-fix.astype(float),[0.0]])[None,:],np.hstack([obj.astype(float),[1.0]])[None,:]])
    bub=np.concatenate(rowsb+[[-1e-9],[0.0]])
    res=lp(Aub,bub,np.r_[np.zeros(NV),-1.0],NV,cap=1e-3)
    if res.status!=0 or res.x[-1]<=0: return None
    thp=rat(res.x[:NV])
    if not (sum(o*t for o,t in zip(obj,thp))<0 and sum(f*t for f,t in zip(fix,thp))>=0): return None
    b1,L1=exactdot(B,th1); ap,Lp=exactdot(A,thp); bp,_=exactdot(B,thp)
    U=F(u1)
    for k in range(S):
        Bth=F(b1[k],L1); base=Bth+F(ap[k],Lp)+F(bp[k],Lp); sl=F(bp[k],Lp)
        if base<0 or base+U*sl<0: return None
    return thp
def mid_piece(n,A,B,a0,obj,fix,ra,h):
    Af=A.astype(float); Bf=B.astype(float); a0f=a0.astype(float); S=len(a0); raf=float(ra); hf=float(h)
    c0a=Af+raf*Bf; c1a=Bf; c1p=Af+raf*Bf; c2p=Bf
    sc=1.0/np.maximum(np.abs(c0a).sum(1),1)
    blocks=[]; rhs=[]
    for w1,w2 in ((0,0),(hf/2,0),(hf,hf*hf)):
        Ma=c0a+w1*c1a; Mp=w1*c1p+w2*c2p
        blocks.append(np.hstack([-Ma*sc[:,None],-Mp*sc[:,None],np.ones((S,1))])); rhs.append(a0f*sc)
    ff=fix.astype(float); of=obj.astype(float)
    extra=[np.r_[-ff,-hh*ff,0.0] for hh in (0,hf)]
    Aub=np.vstack(blocks+[np.array(extra)]); bub=np.concatenate(rhs+[[-1e-9,-1e-9]])
    # min worst-end bound
    A2=np.hstack([Aub[:,:2*NV],np.zeros((len(Aub),1))]); A2=np.vstack([A2,[np.r_[of,0*of,-1.0]],[np.r_[of,hf*of,-1.0]]])
    b2=np.r_[bub,0.0,0.0]
    r0=linprog(np.r_[np.zeros(2*NV),1.0],A_ub=A2,b_ub=b2,bounds=[(None,None)]*(2*NV+1),method='highs')
    if r0.status!=0 or r0.fun>=0: return None
    beta=0.5*r0.fun
    A3=np.vstack([Aub,[np.r_[of,0*of,0.0]],[np.r_[of,hf*of,0.0]]]); b3=np.r_[bub,beta,beta]
    res=linprog(np.r_[np.zeros(2*NV),-1.0],A_ub=A3,b_ub=b3,bounds=[(None,None)]*(2*NV)+[(0,1e-6)],method='highs')
    if res.status!=0: return None
    tha=rat(res.x[:NV]); thp=rat(res.x[NV:2*NV])
    for hh in (F(0),F(h)):
        th=[a+hh*p for a,p in zip(tha,thp)]
        if not (sum(o*t for o,t in zip(obj,th))<0 and sum(f*t for f,t in zip(fix,th))>=0): return None
    Aa,La=exactdot(A,tha); Ba,_=exactdot(B,tha); Ap,Lp=exactdot(A,thp); Bp,_=exactdot(B,thp)
    RA=F(ra); H=F(h)
    for k in range(S):
        c0=F(Aa[k]+RA.numerator*Ba[k]//1 if False else 0)  # placeholder
        c0=F(Aa[k],La)+RA*F(Ba[k],La)+int(a0[k]); c1=F(Ap[k],Lp)+F(Ba[k],La)+RA*F(Bp[k],Lp); c2=F(Bp[k],Lp)
        if c0<0 or c0+H/2*c1<0 or c0+H*c1+H*H*c2<0: return None
    return tha,thp
def inf_piece(n,A,B,a0,obj,fix,R):
    """theta(s)= s t1+s^2 t2+s^3 t3, s=1/r in [0,1/R]; g(s)=(a0+B t1)+s(A t1+B t2)+s^2(A t2+B t3)+s^3 A t3 >=0."""
    from exactlp import solve_exact
    h=1/F(R); S=len(a0)
    W=[[F(1),0,0,0],[F(1),h/3,0,0],[F(1),2*h/3,h*h/3,0],[F(1),h,h*h,h**3]]
    Z=np.zeros((S,NV),dtype=np.int64)
    C=[np.hstack([B,Z,Z]),np.hstack([A,B,Z]),np.hstack([Z,A,B]),np.hstack([Z,Z,A])]
    V=[];c=[]
    for w in W:
        L=1
        for x in w: L=lcm(L,F(x).denominator)
        wi=[int(F(x)*L) for x in w]
        M=sum(O(Ck)*wi[k] for k,Ck in enumerate(C))
        for k in range(S): V.append(list(M[k])); c.append(int(a0[k])*wi[0])
    Zr=[0]*NV
    for w in ([F(1),0,0],[F(1),h/2,0],[F(1),h,h*h]):
        L=1
        for x in w: L=lcm(L,F(x).denominator)
        wi=[int(F(x)*L) for x in w]
        V.append([wi[0]*int(x) for x in fix]+[wi[1]*int(x) for x in fix]+[wi[2]*int(x) for x in fix]); c.append(0)
    for w in ([F(1),F(0)],[F(1),h]):
        L=lcm(F(w[0]).denominator,F(w[1]).denominator); wi=[int(F(x)*L) for x in w]
        V.append(Zr+[-wi[0]*int(x) for x in obj]+[-wi[1]*int(x) for x in obj]); c.append(F(-1,10**12))
    V=[[F(x) for x in row] for row in V]; c=[F(x) for x in c]
    E=[[F(int(x)) for x in obj]+[F(0)]*(2*NV)]; d=[F(0)]
    return solve_exact(V,c,E,d,3*NV)
def certify(n,log=print):
    t0=time.time(); A,B,a0,obj,fix=build(n); N=2*n+2
    th1=theta1(n)
    a1,L=exactdot(A+B,th1)
    assert all(F(int(x),L)+int(y)==0 for x,y in zip(a1,a0)), 'theta1 not exact'
    assert sum(o*t for o,t in zip(obj,th1))==0 and sum(f*t for f,t in zip(fix,th1))==0
    cert=[]; u1=None
    for k in (16,8,4,2,1):
        ap_=anchored_piece(n,A,B,a0,obj,fix,th1,F(0),F(k,N))
        if ap_: u1=F(k,N); cert.append(('anch',F(1),1+u1,ap_[0],ap_[1])); break
    if u1 is None:
        for cand in [F(k,N) for k in (8,4,2,1)]+[F(1,2*N),F(1,4*N)]:
            thp=first_piece(n,A,B,a0,obj,fix,th1,float(cand))
            if thp: u1=cand; cert.append(('first',F(1),1+cand,th1,thp)); break
    if u1 is None: log(f'n={n}: first piece FAILED'); return False
    ra=1+u1; pts=[F(1),ra]; hprev=None
    while True:
        if ra>=3:
            Rint=F(int(ra))
            z,info=inf_piece2(n,A,B,a0,obj,fix,Rint)
            if z: cert.append(('inf',Rint,None,z,None)); break
        h=F(min(max(ra-1,F(1,50)), hprev*F(3,2) if hprev else 10**9)).limit_denominator(10**4)
        while True:
            done=False
            if ra<F(11,10):
                for hh in (h,h*F(9,10),h*F(3,4)):
                    ap_=anchored_piece(n,A,B,a0,obj,fix,th1,ra-1,ra-1+hh)
                    if ap_: cert.append(('anch',ra,ra+hh,ap_[0],ap_[1])); ra=ra+hh; pts.append(ra); hprev=hh; done=True; break
            if done: break
            for hh in (h,h*F(9,10)):
                mp=mid_piece(n,A,B,a0,obj,fix,ra,hh)
                if mp: cert.append(('mid',ra,ra+hh,mp[0],mp[1])); ra=ra+hh; pts.append(ra); hprev=hh; done=True; break
            if done: break
            h=h/2
            if h<F(1,10**7): log(f'n={n}: stuck at r={float(ra)}'); return False
        if ra>10**4: log(f'n={n}: no inf piece'); return False
    pickle.dump(cert,open(f'cert2_n{n}.pkl','wb'))
    log(f'n={n} (N={N}): CERTIFIED all r>1, {len(cert)} pieces, {time.time()-t0:.1f}s; breaks '+', '.join(f'{float(p):.4g}' for p in pts)+', inf'); sys.stdout.flush()
    return True

def inf_piece2(n,A,B,a0,obj,fix,R,cap=1e-3):
    import scipy.sparse as sps, sympy as sp
    h=1/F(R); S=len(a0); nz=3*NV
    Z=np.zeros((S,NV),dtype=np.int64)
    C=[np.hstack([B,Z,Z]),np.hstack([A,B,Z]),np.hstack([Z,A,B]),np.hstack([Z,Z,A])]
    W=[[F(1),F(0),F(0),F(0)],[F(1),h/3,F(0),F(0)],[F(1),2*h/3,h*h/3,F(0)],[F(1),h,h*h,h**3]]
    Cf=[c.astype(float) for c in C]; a0f=a0.astype(float)
    rows=[];rhs=[]
    for w in W:
        M=sum(float(w[k])*Cf[k] for k in range(4)); rows.append(M); rhs.append(-float(w[0])*a0f)   # M z + w0 a0 >= 0  <=> -M z <= w0 a0
    Mall=np.vstack(rows); call=np.concatenate([float(w[0])*a0f for w in W])
    fixf=fix.astype(float); objf=obj.astype(float); Zr=np.zeros(NV)
    extra=[];extrac=[]
    for w in ([1,0,0],[1,float(h)/2,0],[1,float(h),float(h*h)]):
        extra.append(np.r_[w[0]*fixf,w[1]*fixf,w[2]*fixf]); extrac.append(0.0)
    for w in ([1,0],[1,float(h)]):
        extra.append(np.r_[Zr,-w[0]*objf,-w[1]*objf]); extrac.append(-1e-12)
    V=np.vstack([Mall,np.array(extra)]); c=np.r_[call,extrac]
    norms=np.maximum(np.abs(V).sum(1),1e-300)
    Aeq=np.r_[objf,Zr,Zr][None,:]; beq=np.array([0.0])
    def tlp(eqidx):
        mask=np.ones(len(V),bool); mask[list(eqidx)]=False
        Aub=sps.csr_matrix(np.hstack([-V[mask],norms[mask][:,None]]))
        Ae=np.vstack([Aeq]+([V[list(eqidx)]] if eqidx else [])); be=np.r_[beq,-c[list(eqidx)]] if eqidx else beq
        Ae=np.hstack([Ae,np.zeros((len(Ae),1))])
        return linprog(np.r_[np.zeros(nz),-1.0],A_ub=Aub,b_ub=c[mask],A_eq=Ae,b_eq=be,bounds=[(None,None)]*nz+[(0,cap)],method='highs')
    res=tlp([]); eqidx=[]
    if res.status!=0: return None,'lp infeasible'
    if res.x[-1]<=1e-12:
        K=len(V)
        Aub=sps.hstack([sps.csr_matrix(-V),sps.diags(norms)]).tocsr()
        Ae=sps.hstack([sps.csr_matrix(Aeq),sps.csr_matrix((1,K))]).tocsr()
        r2=linprog(np.r_[np.zeros(nz),-np.ones(K)],A_ub=Aub,b_ub=c,A_eq=Ae,b_eq=beq,bounds=[(None,None)]*nz+[(0,1e-7)]*K,method='highs')
        if r2.status!=0: return None,'sum lp fail'
        u=r2.x[nz:]; eqidx=[k for k in range(K) if u[k]<1e-12]
        res=tlp(eqidx)
        if res.status!=0 or res.x[-1]<=1e-13: return None,f'eq handling failed ({len(eqidx)})'
    z=rat(res.x[:nz])
    # exact rows for equalities
    def exact_row(k):
        if k<4*S:
            wi,st=divmod(k,S); w=W[wi]
            vec=[sum(w[q]*int(C[q][st,col]) for q in range(4)) for col in range(nz)]; cc=w[0]*int(a0[st])
        else:
            e=k-4*S
            if e<3:
                w=([F(1),F(0),F(0)],[F(1),h/2,F(0)],[F(1),h,h*h])[e]
                vec=[w[0]*int(x) for x in fix]+[w[1]*int(x) for x in fix]+[w[2]*int(x) for x in fix]; cc=F(0)
            else:
                w=([F(1),F(0)],[F(1),h])[e-3]
                vec=[F(0)]*NV+[-w[0]*int(x) for x in obj]+[-w[1]*int(x) for x in obj]; cc=F(-1,10**12)
        return vec,cc
    EQ=[[F(int(x)) for x in obj]+[F(0)]*(2*NV)]; EQc=[F(0)]
    for k in eqidx: v_,c_=exact_row(k); EQ.append(v_); EQc.append(c_)
    resid=[sum(a*b for a,b in zip(row,z))+cc for row,cc in zip(EQ,EQc)]
    if any(x!=0 for x in resid):
        M=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in row] for row in EQ])
        rr=sp.Matrix([sp.Rational(-x.numerator,x.denominator) for x in resid])
        _,piv=M.T.rref(); Mi=M.extract(list(piv),list(range(nz))); ri=rr.extract(list(piv),[0])
        delta=Mi.T*(Mi*Mi.T).inv()*ri
        z=[zi+F(int(sp.fraction(di)[0]),int(sp.fraction(di)[1])) for zi,di in zip(z,delta)]
        if any(sum(a*b for a,b in zip(row,z))+cc!=0 for row,cc in zip(EQ,EQc)): return None,'projection inconsistent'
    # exact verification of all rows (vectorized)
    Cz=[]; L=1
    for t in z: L=lcm(L,t.denominator)
    zi=np.array([int(t*L) for t in z],dtype=object)
    Cz=[O(Ck).dot(zi) for Ck in C]
    for w in W:
        Lw=1
        for x in w: Lw=lcm(Lw,F(x).denominator)
        wi=[int(F(x)*Lw) for x in w]
        val=sum(wi[q]*Cz[q] for q in range(4))+O(a0)*(wi[0]*L)
        if min(val)<0: return None,'exact residual fail'
    for w in ([F(1),F(0),F(0)],[F(1),h/2,F(0)],[F(1),h,h*h]):
        if sum(w[q]*sum(int(x)*t for x,t in zip(fix,z[q*NV:(q+1)*NV])) for q in range(3))<0: return None,'fix fail'
    o=[sum(int(x)*t for x,t in zip(obj,z[q*NV:(q+1)*NV])) for q in range(3)]
    if not (o[0]==0 and o[1]<0 and o[1]+h*o[2]<0): return None,'bound fail'
    return z,f'ok ({len(eqidx)} eq)'


def anchored_piece(n,A,B,a0,obj,fix,th1,ua,ub):
    """theta(r)=th1+u*(phi+u*psi), u=r-1 in [ua,ub] (ua>0 allowed). R/u = c0+c1 u+c2 u^2 with
    c0=B th1+(A+B)phi, c1=B phi+(A+B)psi, c2=B psi.  Bernstein deg2 on [ua,ub] >=0; obj.(phi+u psi)<0, fix.(phi+u psi)>=0 at ends."""
    Af=A.astype(float); Bf=B.astype(float); S=len(a0)
    b1,L1=exactdot(B,th1); Bth1=np.array([float(F(int(v),L1)) for v in b1])
    AB=Af+Bf; ua_f,ub_f=float(ua),float(ub); hf=ub_f-ua_f
    # c(u) in power basis around ua: c(ua+t) = d0 + d1 t + d2 t^2 with d0=c0+c1 ua+c2 ua^2, d1=c1+2 c2 ua, d2=c2
    # unknowns phi (NV), psi (NV)
    def rows_for(w0,w1,w2):  # combination w0*d0+w1*d1+w2*d2 as (coef_phi, coef_psi, const)
        # d0 = Bth1 + AB phi + ua(B phi + AB psi) + ua^2 B psi
        cphi=w0*(AB+ua_f*Bf)+w1*(Bf); cpsi=w0*(ua_f*AB+ua_f**2*Bf)+w1*(AB+2*ua_f*Bf)+w2*Bf
        cst=w0*Bth1
        return cphi,cpsi,cst
    blocks=[];rhs=[]
    sc=1.0/np.maximum(np.abs(AB).sum(1),1.0)
    for w in ((1,0,0),(1,hf/2,0),(1,hf,hf*hf)):
        cphi,cpsi,cst=rows_for(*w)
        blocks.append(np.hstack([-cphi*sc[:,None],-cpsi*sc[:,None],np.ones((S,1))])); rhs.append(cst*sc)
    ff=fix.astype(float); of=obj.astype(float)
    extra=[np.r_[-ff,-uu*ff,0.0] for uu in (ua_f,ub_f)]
    Aub=np.vstack(blocks+[np.array(extra)]); bub=np.concatenate(rhs+[[-1e-12,-1e-12]])
    A2=np.vstack([np.hstack([Aub[:,:2*NV],np.zeros((len(Aub),1))]),[np.r_[of,ua_f*of,-1.0]],[np.r_[of,ub_f*of,-1.0]]])
    r0=linprog(np.r_[np.zeros(2*NV),1.0],A_ub=A2,b_ub=np.r_[bub,0,0],bounds=[(None,None)]*(2*NV+1),method='highs')
    if r0.status!=0 or r0.fun>=0: return None
    A3=np.vstack([Aub,[np.r_[of,ua_f*of,0.0]],[np.r_[of,ub_f*of,0.0]]]); b3=np.r_[bub,0.5*r0.fun,0.5*r0.fun]
    res=linprog(np.r_[np.zeros(2*NV),-1.0],A_ub=A3,b_ub=b3,bounds=[(None,None)]*(2*NV)+[(0,1e-6)],method='highs')
    if res.status!=0: return None
    phi=rat(res.x[:NV],10**12); psi=rat(res.x[NV:2*NV],10**12)
    UA,UB=F(ua),F(ub)
    for uu in (UA,UB):
        v=[a+uu*b for a,b in zip(phi,psi)]
        if not (sum(int(o)*t for o,t in zip(obj,v))<0 and sum(int(f)*t for f,t in zip(fix,v))>=0): return None
    ap,Lp=exactdot(A,phi); bp,_=exactdot(B,phi); aq,Lq=exactdot(A,psi); bq,_=exactdot(B,psi)
    H=UB-UA
    for k in range(S):
        Bt=F(int(b1[k]),L1); ABphi=F(int(ap[k]+bp[k]),Lp); Bphi=F(int(bp[k]),Lp); ABpsi=F(int(aq[k]+bq[k]),Lq); Bpsi=F(int(bq[k]),Lq)
        c0=Bt+ABphi; c1=Bphi+ABpsi; c2=Bpsi
        d0=c0+c1*UA+c2*UA*UA; d1=c1+2*c2*UA; d2=c2
        if d0<0 or d0+H/2*d1<0 or d0+H*d1+H*H*d2<0: return None
    return phi,psi

if __name__=="__main__":
    for n in range(int(sys.argv[1]),int(sys.argv[2])+1,int(sys.argv[3]) if len(sys.argv)>3 else 1):
        certify(n)
