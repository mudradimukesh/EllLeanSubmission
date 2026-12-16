"""Export per-n certificates (table certs tcert_n*.pkl and quadratic cert2_n*.pkl) to the integer stream read by
EllFormal/DataN.lean, and run an exact Python mirror of the Lean checker chkPiece/chkCover."""
import pickle, sys
from fractions import Fraction as F
from math import lcm, comb

# ---------- int polynomial helpers (lists low->high) ----------
def padd(p,q):
    m=max(len(p),len(q)); return [(p[k] if k<len(p) else 0)+(q[k] if k<len(q) else 0) for k in range(m)]
def pmul(p,q):
    if not p or not q: return []
    o=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q): o[i+j]+=a*b
    return o
def psc(c,p): return [c*x for x in p]
def ppow(p,k):
    o=[1]
    for _ in range(k): o=pmul(o,p)
    return o
def trim(p):
    p=list(p)
    while p and p[-1]==0: p.pop()
    return p
def bsub(a,b,q,d,p):
    out=[]
    for j,c in enumerate(p):
        out=padd(out,psc(c,pmul(ppow([a,b],j),ppow([q,q],d-j))))
    return out
def endv(b,q,d,p): return sum(c*b**j*q**(d-j) for j,c in enumerate(p))
def tok(x):
    x=F(x); return str(x.numerator) if x.denominator==1 else f'{x.numerator}/{x.denominator}'
def boxnn(B,p):
    a,b,q,d=B
    if not(q>0 and a<b and len(p)<=d+1): return False
    return all(c>=0 for c in bsub(a,b,q,d,p)) and endv(b,q,d,p)>=0
def boxpos(B,p):
    a,b,q,d=B
    if not(q>0 and a<b and len(p)<=d+1): return False
    s=bsub(a,b,q,d,p)
    return len(s)>0 and all(c>0 for c in s) and endv(b,q,d,p)>0
def pdivlin(p,c):
    p=[F(x) for x in p]
    """divide p by (v-c); return (quotient, remainder)"""
    p=list(p); n=len(p)
    if n==0: return [],0
    q=[0]*(n-1); acc=0
    for k in reversed(range(n)):
        acc=acc*c+p[k]
        if k>0: q[k-1]=acc
    return q,acc

def resGH(n,i,j,a,b,rN,rD,cD,P):
    p=P(i,j,a,b); S=n+1; H=2*n; ni=n-i; nj=n-j; na=1-a; nb=1-b
    up=lambda w,t: psc(w,padd(pmul(rN,p),psc(-1,pmul(rD,t))))
    dn=lambda w,t: psc(w,padd(pmul(rD,p),psc(-1,pmul(rN,t))))
    R=[]
    R=padd(R,up(ni*((i+j)*S+a*H),P(i+1,j,a,b)))
    R=padd(R,up(nj*((i+j)*S+b*H),P(i,j+1,a,b)))
    if a==0: R=padd(R,up(i*S+b*H,P(i,j,1,b)))
    if b==0: R=padd(R,up(j*S+a*H,P(i,j,a,1)))
    R=padd(R,dn(i*((ni+nj)*S+na*H),P(i-1 if i>0 else 0,j,a,b)))
    R=padd(R,dn(j*((ni+nj)*S+nb*H),P(i,j-1 if j>0 else 0,a,b)))
    if a==1: R=padd(R,dn(ni*S+nb*H,P(i,j,0,b)))
    if b==1: R=padd(R,dn(nj*S+na*H,P(i,j,a,0)))
    R=padd(R,psc(-(n*(a+b)-i-j),pmul(cD,rD)))
    return R

def quadPH(th,X,Y,Z,a,b):
    if (a,b)==(0,0): return padd(padd(psc((X+Y)*Z,th[0]),psc(X*X+Y*Y,th[1])),psc(X*Y,th[2]))
    if (a,b)==(1,0): mons=[Z*Z,X*Z,Y*Z,X*X,X*Y,Y*Y]
    elif (a,b)==(0,1): mons=[Z*Z,Y*Z,X*Z,Y*Y,X*Y,X*X]
    else:
        return padd(padd(padd(psc(Z*Z,th[9]),psc((X+Y)*Z,th[10])),psc(X*X+Y*Y,th[11])),psc(X*Y,th[12]))
    o=[]
    for c,m in zip(th[3:9],mons): o=padd(o,psc(m,c))
    return o

def sidx(n,i,j,a,b): return ((i*(n+1)+j)*2+a)*2+b

class Piece:
    pass

def mk_piece(n,inf,lo,hi,polys_rat,theta=False,d=4):
    """polys_rat: theta -> list of 13 rational polys in v ; table -> dict state->rational poly in v (all states)."""
    pc=Piece(); pc.inf=inf; pc.theta=theta
    if inf:
        R=lo; assert R.denominator==1; pc.bx=(0,1,int(R),d)
    else:
        q=lcm(lo.denominator,hi.denominator); pc.bx=(int(lo*q),int(hi*q),q,d)
    if theta:
        pc.th=[[F(c) for c in p] for p in polys_rat]
        pc.L=n*n
        pc.tab={}
        for i in range(n+1):
            for j in range(n+1):
                for a in (0,1):
                    for b in (0,1): pc.tab[(i,j,a,b)]=trim(quadPH(pc.th,i,j,n,a,b))
    else:
        pc.L=1; pc.tab={s:trim([F(c) for c in p]) for s,p in polys_rat.items()}
    P=lambda i,j,a,b: pc.tab.get((i,j,a,b),[]) if (i<=n and j<=n and a<=1 and b<=1) else []
    pc.P=P
    bnd=padd(padd(psc(n,padd(P(1,0,0,0),P(0,1,0,0))),P(0,0,1,0)),P(0,0,0,1))
    bnd=trim(bnd)
    bc=0 if inf else 1; k=0; cur=bnd
    while True:
        qq,rem=pdivlin(cur,bc)
        if rem!=0 or not cur: break
        cur=qq; k+=1
    if not inf and lo!=1: k=0; cur=bnd
    pc.bc=bc; pc.bk=k; pc.bQ=trim(psc(-1,cur))
    return pc

def check_piece(n,pc):
    P=pc.P; ok=True; why=[]
    if not pc.L>0: why.append('L')
    if trim(P(0,0,0,0)): why.append('ext')
    if not boxnn(pc.bx,P(n,n,1,1)): why.append('fix')
    if not (pc.bk==0 or (pc.bc<=0 if pc.inf else pc.bc<=1)): why.append('bc')
    if trim(padd(padd(padd(psc(n,padd(P(1,0,0,0),P(0,1,0,0))),P(0,0,1,0)),P(0,0,0,1)),pmul(ppow([-pc.bc,1],pc.bk),pc.bQ))): why.append('bz')
    if not boxpos(pc.bx,pc.bQ): why.append('bpos')
    rN=[1] if pc.inf else [0,1]; rD=[0,1] if pc.inf else [1]
    bad=0
    for i in range(n+1):
        for j in range(n+1):
            for a in (0,1):
                for b in (0,1):
                    if (i,j,a,b) in ((0,0,0,0),(n,n,1,1)): continue
                    R=resGH(n,i,j,a,b,rN,rD,[pc.L],P)
                    if not boxnn(pc.bx,R): bad+=1
    if bad: why.append(f'res{bad}')
    return why

def from_tcert(n):
    C=pickle.load(open(f'tcert_n{n}.pkl','rb')); reps=C['reps']; idx={s:k for k,s in enumerate(reps)}
    canon=lambda s: min(s,(s[1],s[0],s[3],s[2]))
    states=[(i,j,a,b) for i in range(n+1) for j in range(n+1) for a in (0,1) for b in (0,1)]
    P1=[F((n*a-i)+(n*b-j),n*(n+3)) for (i,j,a,b) in reps]
    out=[]
    for kind,lo,hi,d1,d2 in C['cert']:
        if kind=='anch':
            polys=[[P1[k]-d1[k]+d2[k], d1[k]-2*d2[k], d2[k]] for k in range(len(reps))]
            out.append(mk_piece(n,False,F(lo),F(hi),{s:polys[idx[canon(s)]] for s in states}))
        elif kind=='mid':
            polys=[[d1[k]-F(lo)*d2[k], d2[k]] for k in range(len(reps))]
            out.append(mk_piece(n,False,F(lo),F(hi),{s:polys[idx[canon(s)]] for s in states}))
        else:
            t1,t2,t3=d1
            polys=[[0,t1[k],t2[k],t3[k]] for k in range(len(reps))]
            out.append(mk_piece(n,True,F(lo),None,{s:polys[idx[canon(s)]] for s in states}))
    return out

def theta1(n):
    d=F(1,n+3); t=[F(0)]*13
    t[0]=-d; t[3]=d; t[4]=-d; t[5]=-d; t[9]=2*d; t[10]=-d
    return t
def from_cert2(n):
    C=pickle.load(open(f'cert2_n{n}.pkl','rb')); out=[]
    for kind,lo,hi,A,B in C:
        if kind=='first': th=[[a-b,b] for a,b in zip(A,B)]; out.append(mk_piece(n,False,F(1),F(hi),th,theta=True))
        elif kind=='mid': th=[[a-lo*b,b] for a,b in zip(A,B)]; out.append(mk_piece(n,False,F(lo),F(hi),th,theta=True))
        elif kind=='anch':
            th=[[t-a+b,a-2*b,b] for t,a,b in zip(theta1(n),A,B)]; out.append(mk_piece(n,False,F(lo),F(hi),th,theta=True))
        else:
            z=A; NV=len(z)//3; th=[[0,x,y,w] for x,y,w in zip(z[:NV],z[NV:2*NV],z[2*NV:])]
            out.append(mk_piece(n,True,F(lo),None,th,theta=True))
    return out

def encode(n,pieces):
    toks=[n,len(pieces)]
    for pc in pieces:
        toks+= [1 if pc.inf else 0, *pc.bx, pc.L, pc.bc, pc.bk, len(pc.bQ), *pc.bQ]
        if pc.theta:
            toks+=[1]
            for p in pc.th: toks+=[len(p),*p]
        else:
            toks+=[0]
            for i in range(n+1):
                for j in range(n+1):
                    for a in (0,1):
                        for b in (0,1):
                            p=pc.tab[(i,j,a,b)]; toks+=[len(p),*p]
    return ' '.join(map(tok,toks))

if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        ps=from_tcert(n) if n<=16 else from_cert2(n)
        bad=[(k,w) for k,pc in enumerate(ps) if (w:=check_piece(n,pc))]
        print(n,len(ps),'pieces; mirror:', 'OK' if not bad else bad, flush=True)
        open(f'lean/data/n{n}.txt','w').write(encode(n,ps))
