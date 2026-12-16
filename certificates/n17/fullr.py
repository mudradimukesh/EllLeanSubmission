"""Rigorous all-r certificate for a fixed n, using psi = r^{-m} P_ab(i/n,j/n), P quadratic (14 params).
Residual at state s:  R_s(r) = A_s(th) + r*B_s(th), linear in r and in th.
Pieces: (1,r1] with th(r)=th1+(r-1)th' (th1 exact r=1 solution), [r_k,r_{k+1}] with fixed th, [R,inf) fixed th.
Conditions per piece checked EXACTLY in rational arithmetic."""
import chain, numpy as np, sys, time
from fractions import Fraction as F
from scipy.optimize import linprog
NV=14
def feats(n,i,j,a,b):
    x=F(i,n); y=F(j,n); v=[F(0)]*NV
    if (a,b)==(0,0): v[0]=x+y; v[1]=x*x+y*y; v[2]=x*y
    elif (a,b)==(1,0): v[3]=F(1); v[4]=x; v[5]=y; v[6]=x*x; v[7]=x*y; v[8]=y*y
    elif (a,b)==(0,1): v[3]=F(1); v[4]=y; v[5]=x; v[6]=y*y; v[7]=x*y; v[8]=x*x
    else: v[9]=F(1); v[10]=x+y; v[11]=x*x+y*y; v[12]=x*y
    return v
def build(n):
    T=chain.transitions(n)
    rows=[]  # (a_vec, a0, b_vec) exact
    for s,l in T.items():
        i,j,a,b=s; D=(n*a-i)+(n*b-j); fs=feats(n,*s)
        av=[F(0)]*NV; bv=[F(0)]*NV
        for t,c0,c1 in l:
            ft=feats(n,*t)
            if c1:   # c1*(r*Ps - Pt)
                for k in range(NV): bv[k]+=c1*fs[k]; av[k]-=c1*ft[k]
            if c0:   # c0*(Ps - r*Pt)
                for k in range(NV): av[k]+=c0*fs[k]; bv[k]-=c0*ft[k]
        rows.append((av,F(-D),bv))
    starts=[feats(n,1,0,0,0),feats(n,0,1,0,0)]
    obj=[n*(starts[0][k]+starts[1][k])+2*feats(n,0,0,1,0)[k]*0 for k in range(NV)]
    hs=feats(n,0,0,1,0); hs2=feats(n,0,0,0,1)
    obj=[n*(starts[0][k]+starts[1][k])+hs[k]+hs2[k] for k in range(NV)]   # sum over starts of P (bound = obj.th / r)
    fixv=feats(n,n,n,1,1)
    return rows,obj,fixv
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def exact_r1(n,rows,fixv):
    """Solve A_s(th)+B_s(th)=0 for all s exactly, with fix(th)=0. Returns rational th."""
    import sympy as sp
    M=[[a+b for a,b in zip(av,bv)] for av,a0,bv in rows]; rhs=[-a0 for av,a0,bv in rows]
    M.append(list(fixv)); rhs.append(F(0))
    # choose a small subset of rows spanning the row space (float), solve exactly there, verify on all
    Mf=np.array([[float(z) for z in row] for row in M]); sel=[len(M)-1]; cur=Mf[[len(M)-1]]
    for k in np.argsort(-np.abs(Mf).sum(1)):
        cand=np.vstack([cur,Mf[k]])
        if np.linalg.matrix_rank(cand,tol=1e-9*np.abs(cand).max())>cur.shape[0]: sel.append(k); cur=cand
        if cur.shape[0]>=NV: break
    M=[M[k] for k in sel]; rhs=[rhs[k] for k in sel]
    Ms=sp.Matrix([[sp.Rational(z.numerator,z.denominator) for z in row] for row in M]); rs=sp.Matrix([sp.Rational(z.numerator,z.denominator) for z in rhs])
    sol,params=Ms.gauss_jordan_solve(rs)
    sol=sol.subs({p:0 for p in params})
    th=[F(int(sp.fraction(z)[0]),int(sp.fraction(z)[1])) for z in sol]
    assert all(dot([a+b for a,b in zip(av,bv)],th)+a0==0 for av,a0,bv in rows)
    return th
def lp(Aub,bub,c,extra_eq=None):
    bnds=[(None,None)]*NV+([(0,1e-3)] if len(c)>NV else [])
    res=linprog(c,A_ub=np.array(Aub,dtype=float),b_ub=np.array(bub,dtype=float),bounds=bnds,method='highs')
    return res
def rat(v): return [F(float(z)).limit_denominator(10**9) for z in v]
def first_piece(n,rows,obj,fixv,th1,u1):
    """th(r)=th1+u th'. Need for u in (0,u1]: g_s(u)=[B(th1)+A(th')+B(th')]+u*B(th') >=0 ; obj.th'<0 ; fix.th'>=0."""
    Aub=[];bub=[]
    for av,a0,bv in rows:
        Bth1=dot(bv,th1)
        lin0=[a+b for a,b in zip(av,bv)]
        for u in (0,u1):
            coef=[l+u*b for l,b in zip(lin0,bv)]
            Aub.append([-float(z) for z in coef]+[1.0]); bub.append(float(Bth1))
    Aub.append([-float(z) for z in fixv]+[0.0]); bub.append(-1e-9)
    Aub.append([float(z) for z in obj]+[1.0]); bub.append(0.0)       # obj.th' <= -t
    res=lp(Aub,bub,[0.0]*NV+[-1.0]) if True else None
    if res.status!=0 or res.x[-1]<=0: return None
    thp=rat(res.x[:NV])
    ok=dot(obj,thp)<0 and dot(fixv,thp)>=0
    U=F(u1)
    for av,a0,bv in rows:
        Bth1=dot(bv,th1); base=Bth1+dot(av,thp)+dot(bv,thp); sl=dot(bv,thp)
        if base<0 or base+U*sl<0: ok=False; break
    return thp if ok else None
def mid_piece(n,rows,obj,fixv,ra,rb):
    Aub=[];bub=[]
    for av,a0,bv in rows:
        for rr in (ra,rb):
            coef=[a+rr*b for a,b in zip(av,bv)]
            Aub.append([-float(z) for z in coef]+[1.0]); bub.append(float(a0))
    Aub.append([-float(z) for z in fixv]+[0.0]); bub.append(-1e-9)
    res0=lp(Aub[:],bub[:],[float(z) for z in obj]+[0.0])
    if res0.status!=0 or res0.fun>=0: return None
    Aub.append([float(z) for z in obj]+[0.0]); bub.append(0.5*res0.fun)
    res=lp(Aub,bub,[0.0]*NV+[-1.0])
    if res.status!=0: return None
    th=rat(res.x[:NV]); ok=dot(obj,th)<0 and dot(fixv,th)>=0
    RA,RB=F(ra),F(rb)
    if ok:
        for av,a0,bv in rows:
            A=dot(av,th)+a0; B=dot(bv,th)
            if A+RA*B<0 or A+RB*B<0: ok=False; break
    return th if ok else None
def last_piece(n,rows,obj,fixv,R):
    Aub=[];bub=[]
    for av,a0,bv in rows:
        Aub.append([-float(z) for z in bv]+[1.0]); bub.append(0.0)
        coef=[a+R*b for a,b in zip(av,bv)]
        Aub.append([-float(z) for z in coef]+[1.0]); bub.append(float(a0))
    Aub.append([-float(z) for z in fixv]+[0.0]); bub.append(-1e-9)
    res0=lp(Aub[:],bub[:],[float(z) for z in obj]+[0.0])
    if res0.status!=0 or res0.fun>=0: return None
    Aub.append([float(z) for z in obj]+[0.0]); bub.append(0.5*res0.fun)
    res=lp(Aub,bub,[0.0]*NV+[-1.0])
    if res.status!=0: return None
    th=rat(res.x[:NV]); ok=dot(obj,th)<0 and dot(fixv,th)>=0
    RR=F(R)
    if ok:
        for av,a0,bv in rows:
            A=dot(av,th)+a0; B=dot(bv,th)
            if B<0 or A+RR*B<0: ok=False; break
    return th if ok else None
def certify_n(n,log=print):
    t0=time.time(); rows,obj,fixv=build(n); N=2*n+2
    th1=exact_r1(n,rows,fixv)
    pieces=[]
    # first piece
    u1=None
    for cand in [1.0/N*k for k in (8,4,2,1,0.5,0.25)]:
        thp=first_piece(n,rows,obj,fixv,th1,cand)
        if thp: u1=cand; pieces.append(('first',1,1+cand)); break
    if u1 is None: log(f'n={n}: first piece FAILED'); return False
    ra=1+u1
    R=None
    while True:
        thl=last_piece(n,rows,obj,fixv,ra)
        if thl: pieces.append(('last',ra,'inf')); break
        rb=ra*1.5
        while True:
            th=mid_piece(n,rows,obj,fixv,ra,rb)
            if th: pieces.append(('mid',ra,rb)); ra=rb; break
            rb=ra+(rb-ra)/2
            if rb-ra<1e-6: log(f'n={n}: stuck at r={ra}'); return False
    log(f'n={n} (N={N}): CERTIFIED for all r>1 with {len(pieces)} pieces, {time.time()-t0:.1f}s; breakpoints '+', '.join(f'{p[1]:.4g}' for p in pieces[1:]))
    return True
if False:
    for n in range(int(sys.argv[1]),int(sys.argv[2])+1,int(sys.argv[3]) if len(sys.argv)>3 else 1):
        certify_n(n)

def mid_piece_lin(n,rows,obj,fixv,ra,h):
    """theta(r)=tha+(r-ra)thp on [ra,ra+h]; Bernstein-quadratic residual >=0; bound<0 and fix>=0 at both ends."""
    Aub=[];bub=[]
    Z=[0.0]*NV
    for av,a0,bv in rows:
        # c0 = A(tha)+ra B(tha) + a0 ; c1 = A(thp)+B(tha)+ra B(thp) ; c2 = B(thp)
        c0a=[a+ra*b for a,b in zip(av,bv)]; c0p=[0.0]*NV
        c1a=list(bv); c1p=[a+ra*b for a,b in zip(av,bv)]
        c2a=[0.0]*NV; c2p=list(bv)
        for (wa,wp,w0) in [(c0a,c0p,1.0),([x+h/2*y for x,y in zip(c0a,c1a)],[x+h/2*y for x,y in zip(c0p,c1p)],1.0),
                           ([x+h*y+h*h*z for x,y,z in zip(c0a,c1a,c2a)],[x+h*y+h*h*z for x,y,z in zip(c0p,c1p,c2p)],1.0)]:
            Aub.append([-float(z) for z in wa]+[-float(z) for z in wp]+[1.0]); bub.append(float(a0)*w0)
    for hh in (0.0,h):
        Aub.append([-float(z) for z in fixv]+[-hh*float(z) for z in fixv]+[0.0]); bub.append(-1e-9)
    objf=[float(z) for z in obj]
    # minimize worst-end bound: introduce via two constraints obj.th(r)<=beta ; minimize beta  -> use LP with extra var
    A2=[row[:2*NV]+[0.0,0.0] for row in Aub]; 
    A2=[row[:2*NV]+[0.0]+[0.0] for row in Aub]
    A2=[r_[:2*NV]+[0.0] for r_ in Aub]
    for hh in (0.0,h):
        A2.append(objf+[hh*z for z in objf]+[-1.0]); 
    b2=bub+[0.0,0.0]
    res0=linprog([0.0]*(2*NV)+[1.0],A_ub=np.array(A2),b_ub=np.array(b2),bounds=[(None,None)]*(2*NV)+[(None,None)],method='highs')
    if res0.status!=0 or res0.fun>=0: return None
    beta=0.5*res0.fun
    A3=[r_ for r_ in Aub]
    for hh in (0.0,h): A3.append(objf+[hh*z for z in objf]+[0.0]); 
    b3=bub+[beta,beta]
    res=linprog([0.0]*(2*NV)+[-1.0],A_ub=np.array(A3),b_ub=np.array(b3),bounds=[(None,None)]*(2*NV)+[(0,1e-6)],method='highs')
    if res.status!=0: return None
    tha=rat(res.x[:NV]); thp=rat(res.x[NV:2*NV]); H=F(h); RA=F(ra)
    ok=all(dot(obj,[a+hh*p for a,p in zip(tha,thp)])<0 and dot(fixv,[a+hh*p for a,p in zip(tha,thp)])>=0 for hh in (F(0),H))
    if ok:
        for av,a0,bv in rows:
            c0=dot(av,tha)+RA*dot(bv,tha)+a0; c1=dot(av,thp)+dot(bv,tha)+RA*dot(bv,thp); c2=dot(bv,thp)
            if c0<0 or c0+H/2*c1<0 or c0+H*c1+H*H*c2<0: ok=False; break
    return (tha,thp) if ok else None
def certify_n2(n,log=print,rmax_factor=1.5):
    t0=time.time(); rows,obj,fixv=build(n); N=2*n+2
    th1=exact_r1(n,rows,fixv)
    assert dot(obj,th1)==0 and dot(fixv,th1)==0
    u1=None; cert=[]
    for cand in [1.0/N*k for k in (8,4,2,1,0.5,0.25,0.125)]:
        thp=first_piece(n,rows,obj,fixv,th1,cand)
        if thp: u1=cand; cert.append(('first',F(1),F(1)+F(cand),th1,thp)); break
    if u1 is None: log(f'n={n}: first piece FAILED'); return False
    ra=F(1)+F(u1); pieces=[1,ra]
    while True:
        if ra>=3:
            zinf,info=inf_piece(n,rows,obj,fixv,ra)
            if zinf: cert.append(('inf',ra,None,zinf,None)); break
        h=max(ra-1,F(1,50)); h=F(h).limit_denominator(10**4)
        while True:
            mp=mid_piece_lin(n,rows,obj,fixv,ra,h)
            if mp: cert.append(('mid',ra,ra+h,mp[0],mp[1])); ra=ra+h; pieces.append(ra); break
            h/=2
            if h<F(1,10**7): log(f'n={n}: stuck at r={float(ra)}'); return False

        if ra>1e4: log(f'n={n}: no last piece up to {ra}'); return False
    import pickle; pickle.dump(cert,open(f'cert_n{n}.pkl','wb'))
    log(f'n={n} (N={N}): CERTIFIED for all r>1, {len(pieces)} pieces, {time.time()-t0:.1f}s; breakpoints '+', '.join(f'{float(p):.4g}' for p in pieces)+', inf',)
    return True

def last_piece_s(n,rows,obj,fixv,R):
    """r in [R,inf), s=1/r in (0,s1], theta(s)=t0+s t1+s^2 t2.  s*Residual cubic in s (Bernstein deg 3 >=0);
    obj.theta(s) = o0+o1 s+o2 s^2 with o0=o1=0, o2<=-delta; fix.theta(s)>=0 (Bernstein deg2)."""
    s1=1.0/R; nv3=3*NV
    def bern3(c):  # c=[c0,c1,c2,c3] as coefficient vectors (lists of length nv3) of polynomial in s on [0,s1]
        h=s1; # Bernstein coeffs: b0=c0, b1=c0+h c1/3, b2=c0+2h c1/3+h^2 c2/3, b3=c0+h c1+h^2 c2+h^3 c3
        f=lambda w: [sum(wk*ck[i] for wk,ck in zip(w,c)) for i in range(len(c[0]))]
        return [f([1,0,0,0]),f([1,h/3,0,0]),f([1,2*h/3,h*h/3,0]),f([1,h,h*h,h**3])]
    Aub=[];bub=[]
    Zv=[0.0]*NV
    for av,a0,bv in rows:
        A_=[float(z) for z in av]; B_=[float(z) for z in bv]; a0f=float(a0)
        # sR = B(t0) + s[A(t0)+a0+B(t1)] + s^2[A(t1)+B(t2)] + s^3 A(t2); constants: s^1 term has a0
        c0=B_+Zv+Zv; c1=A_+B_+Zv; c2=Zv+A_+B_; c3=Zv+Zv+A_
        consts=[0.0,a0f,0.0,0.0]
        bc=bern3([c0,c1,c2,c3])
        h=s1; cb=[consts[0],consts[0]+h*consts[1]/3,consts[0]+2*h*consts[1]/3+h*h*consts[2]/3,consts[0]+h*consts[1]+h*h*consts[2]+h**3*consts[3]]
        for vec,cst in zip(bc,cb):
            Aub.append([-v for v in vec]+[1.0]); bub.append(cst)
    of=[float(z) for z in obj]; ff=[float(z) for z in fixv]
    h=s1
    for w in ([1,0,0],[1,h/2,0],[1,h,h*h]):
        Aub.append([-w[0]*z for z in ff]+[-w[1]*z for z in ff]+[-w[2]*z for z in ff]+[0.0]); bub.append(-1e-12)
    Aeq=[of+Zv+Zv+[0.0], Zv+of+Zv+[0.0]]; beq=[0.0,0.0]
    Aub.append(Zv+Zv+of+[0.0]); bub.append(-1e-9)
    res=linprog([0.0]*nv3+[-1.0],A_ub=np.array(Aub),b_ub=np.array(bub),A_eq=np.array(Aeq),b_eq=np.array(beq),
                bounds=[(None,None)]*nv3+[(0,1e-6)],method='highs')
    if res.status!=0: return None
    t0=rat(res.x[:NV]); t1=rat(res.x[NV:2*NV]); t2=rat(res.x[2*NV:3*NV])
    # exact: enforce o0=o1=0 exactly by projecting? check exactly instead
    S1=F(1)/F(R).limit_denominator(10**6) if not isinstance(R,F) else 1/R
    o=[dot(obj,t) for t in (t0,t1,t2)]
    if not (o[0]==0 and o[1]==0 and o[2]<0):
        # fix rounding: adjust t0,t1 along a direction d with obj.d != 0 (use coordinate with largest |obj|)
        k=max(range(NV),key=lambda q:abs(obj[q]))
        t0=list(t0); t1=list(t1)
        t0[k]-=o[0]/obj[k]; t1[k]-=o[1]/obj[k]
        o=[dot(obj,t) for t in (t0,t1,t2)]
        if not (o[0]==0 and o[1]==0 and o[2]<0): return None
    hS=S1
    for t_ in [(F(1),F(0),F(0)),(F(1),hS/2,F(0)),(F(1),hS,hS*hS)]:
        if dot(fixv,[t_[0]*a+t_[1]*b+t_[2]*c for a,b,c in zip(t0,t1,t2)])<0: return None
    for av,a0,bv in rows:
        Bt0=dot(bv,t0); At0=dot(av,t0); Bt1=dot(bv,t1); At1=dot(av,t1); Bt2=dot(bv,t2); At2=dot(av,t2)
        c=[Bt0, At0+a0+Bt1, At1+Bt2, At2]
        b=[c[0], c[0]+hS*c[1]/3, c[0]+2*hS*c[1]/3+hS*hS*c[2]/3, c[0]+hS*c[1]+hS*hS*c[2]+hS**3*c[3]]
        if min(b)<0: return None
    return (t0,t1,t2)

def last_piece_s2(n,rows,obj,fixv,R,cap=1e-6):
    """theta(s)= s t1 + s^2 t2 + s^3 t3 (s=1/r).  R/1 >=0 <=> g(s)=(a0+B t1)+s(A t1+B t2)+s^2(A t2+B t3)+s^3 A t3 >=0 on [0,s1].
    bound = s^2 o1 + s^3 o2 + s^4 o3 with o1=0, and o2+s o3 <= -delta on [0,s1]. fix: fix.theta(s)/s = f1+s f2+s^2 f3 >=0."""
    s1=1.0/R; Zv=[0.0]*NV; h=s1
    W=[[1,0,0,0],[1,h/3,0,0],[1,2*h/3,h*h/3,0],[1,h,h*h,h**3]]
    Aub=[];bub=[]
    for av,a0,bv in rows:
        A_=[float(z) for z in av]; B_=[float(z) for z in bv]
        c=[B_+Zv+Zv, A_+B_+Zv, Zv+A_+B_, Zv+Zv+A_]; const=[float(a0),0,0,0]
        for w in W:
            vec=[sum(w[k]*c[k][i] for k in range(4)) for i in range(3*NV)]; cst=sum(w[k]*const[k] for k in range(4))
            Aub.append([-v for v in vec]+[1.0]); bub.append(cst)
    of=[float(z) for z in obj]; ff=[float(z) for z in fixv]
    for w in ([1,0,0],[1,h/2,0],[1,h,h*h]):
        Aub.append([-w[0]*z for z in ff]+[-w[1]*z for z in ff]+[-w[2]*z for z in ff]+[0.0]); bub.append(-1e-12)
    for w in ([1,0],[1,h]):
        Aub.append(Zv+[w[0]*z for z in of]+[w[1]*z for z in of]+[0.0]); bub.append(-1e-9)
    Aeq=[of+Zv+Zv+[0.0]]; beq=[0.0]
    res=linprog([0.0]*(3*NV)+[-1.0],A_ub=np.array(Aub),b_ub=np.array(bub),A_eq=np.array(Aeq),b_eq=np.array(beq),
                bounds=[(None,None)]*(3*NV)+[(0,cap)],method='highs')
    if res.status!=0: return None,('lp',res.status)
    t1=rat(res.x[:NV]); t2=rat(res.x[NV:2*NV]); t3=rat(res.x[2*NV:3*NV]); slack=res.x[-1]
    k=max(range(NV),key=lambda q:abs(obj[q])); t1=list(t1); t1[k]-=dot(obj,t1)/obj[k]
    S1=1/F(R).limit_denominator(10**6); hS=S1
    o2,o3=dot(obj,t2),dot(obj,t3)
    if not (o2<0 and o2+hS*o3<0): return None,('bound',slack)
    for w in [(1,0,0),(1,hS/2,0),(1,hS,hS*hS)]:
        if dot(fixv,[w[0]*a+w[1]*b+w[2]*c for a,b,c in zip(t1,t2,t3)])<0: return None,('fix',slack)
    for av,a0,bv in rows:
        c=[a0+dot(bv,t1), dot(av,t1)+dot(bv,t2), dot(av,t2)+dot(bv,t3), dot(av,t3)]
        b=[c[0], c[0]+hS*c[1]/3, c[0]+2*hS*c[1]/3+hS*hS*c[2]/3, c[0]+hS*c[1]+hS*hS*c[2]+hS**3*c[3]]
        if min(b)<0: return None,('res',slack,float(min(b)))
    return (t1,t2,t3),('ok',slack)

def inf_piece(n,rows,obj,fixv,R):
    """r in [R,inf). theta(s)=s t1+s^2 t2+s^3 t3, s=1/r in [0,1/R]."""
    from exactlp import solve_exact
    S1=1/F(R); h=S1; Z=[F(0)]*NV; nz=3*NV
    W=[[F(1),0,0,0],[F(1),h/3,0,0],[F(1),2*h/3,h*h/3,0],[F(1),h,h*h,h**3]]
    V=[];c=[]
    for av,a0,bv in rows:
        cc=[bv+Z+Z, av+bv+Z, Z+av+bv, Z+Z+av]; const=[a0,F(0),F(0),F(0)]
        for w in W:
            V.append([sum(w[k]*cc[k][i] for k in range(4)) for i in range(nz)]); c.append(sum(w[k]*const[k] for k in range(4)))
    for w in ([F(1),0,0],[F(1),h/2,0],[F(1),h,h*h]):
        V.append([w[0]*x for x in fixv]+[w[1]*x for x in fixv]+[w[2]*x for x in fixv]); c.append(F(0))
    # bound: -(o2+s o3) >= margin  at s=0,h  ;  use margin delta relative
    for w in ([F(1),F(0)],[F(1),h]):
        V.append(Z+[-w[0]*x for x in obj]+[-w[1]*x for x in obj]); c.append(F(-1,10**12))
    E=[list(obj)+Z+Z]; d=[F(0)]
    z,info=solve_exact(V,c,E,d,nz)
    return z,info

if __name__=="__main__":
    for n in range(int(sys.argv[1]),int(sys.argv[2])+1,int(sys.argv[3]) if len(sys.argv)>3 else 1):
        certify_n2(n); sys.stdout.flush()
