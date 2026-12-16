import sys
sys.path.insert(0,'/home/claude/ell')
import lean_export as LE
from fractions import Fraction as F
from math import ceil, comb

def bern_min_1d(p,lo,hi):
    d=len(p)-1
    if d<0: return F(0)
    q=[F(0)]
    for k in reversed(range(len(p))): q=LE.padd(LE.pmul(q,[F(lo),F(hi)-F(lo)]),[F(p[k])])
    q=q+[F(0)]*(d+1-len(q))
    return min(sum(F(comb(k,i),comb(d,i))*q[i] for i in range(k+1)) for k in range(d+1))

def rnd(v,k): return [F(round(F(x)*2**k),2**k) for x in v]

def round_piece(n,C,entry):
    kind,lo,hi,d1,d2=entry
    reps=C['reps']; idx={s:i for i,s in enumerate(reps)}
    canon=lambda s: min(s,(s[1],s[0],s[3],s[2]))
    states=[(i,j,a,b) for i in range(n+1) for j in range(n+1) for a in (0,1) for b in (0,1)]
    P1=[F((n*a-i)+(n*b-j),n*(n+3)) for (i,j,a,b) in reps]
    c1=idx[(0,1,0,0)] if (0,1,0,0) in idx else idx[(1,0,0,0)]
    h1=idx[(0,0,0,1)] if (0,0,0,1) in idx else idx[(0,0,1,0)]
    for k in (40,56,72,96,128):
        if kind=='anch':
            ph=rnd(d1,k); ps=rnd(d2,k)
            polys=[[P1[t]-ph[t]+ps[t], ph[t]-2*ps[t], ps[t]] for t in range(len(reps))]
            inf=False
        elif kind=='mid':
            Pa=rnd(d1,k); Pp=rnd(d2,k)
            polys=[[Pa[t]-F(lo)*Pp[t], Pp[t]] for t in range(len(reps))]
            inf=False
        else:
            import reround_inf as RI
            V,c,E,dd,S=RI.build_inf(n,int(lo))
            z=[F(x) for x in d1[0]+d1[1]+d1[2]]
            z2=RI.reround(V,c,E,dd,z,bits=(k,))
            if z2 is None: continue
            t1,t2,t3=z2[:S],z2[S:2*S],z2[2*S:]
            polys=[[0,t1[t],t2[t],t3[t]] for t in range(len(reps))]
            inf=True
        pc=LE.mk_piece(n,inf,F(lo),F(hi) if hi is not None else None,{s:polys[idx[canon(s)]] for s in states})
        why=LE.check_piece(n,pc)
        if not why:
            from math import lcm
            Lden=1
            for p in pc.tab.values():
                for c in p: Lden=lcm(Lden,F(c).denominator)
            return pc,Lden,inf,k
        print('   ',kind,lo,k,why,flush=True)
    raise Exception('rounding failed')

def lit(l): return '['+', '.join(str(int(x)) for x in l)+']'

def export(n):
    C=__import__('pickle').load(open(f'/home/claude/ell/tcert_n{n}.pkl','rb'))
    out=[]
    for entry in C['cert']:
        kind=entry[0]
        pc,L,inf,k=round_piece(n,C,entry)
        tabI={s:[int(c*L) for c in p] for s,p in pc.tab.items()}
        # integer bound
        P=lambda i,j,a,b: tabI.get((i,j,a,b),[])
        bnd=LE.trim(LE.padd(LE.padd(LE.psc(n,LE.padd(P(1,0,0,0),P(0,1,0,0))),P(0,0,1,0)),P(0,0,0,1)))
        cur=bnd
        for _ in range(pc.bk):
            qq,rem=LE.pdivlin(cur,pc.bc); assert rem==0; cur=qq
        Q=[int(-x) for x in cur]; assert all(F(x)==int(F(x)) for x in cur)
        a,b,q,d=pc.bx
        mn=bern_min_1d(Q,F(a,q),F(b,q)); assert mn>0,(n,kind,mn)
        dQ=int(ceil(1/mn))+1
        rows=[]
        for i in range(n+1):
            rj=[]
            for j in range(n+1):
                rj.append('['+', '.join(lit(tabI[(i,j,aa,bb)]) for aa in (0,1) for bb in (0,1))+']')
            rows.append('['+', '.join(rj)+']')
        out.append('{ inf := %s, bx := ⟨%d, %d, %d, 0⟩, L := %d, tab := [%s], bc := %d, bk := %d, bQ := %s, dQ := %d }'%(
            'true' if inf else 'false',a,b,q,L,', '.join(rows),pc.bc,pc.bk,lit(Q),dQ))
        print(n,kind,'bits',k,flush=True)
    return '['+',\n  '.join(out)+']'

if __name__=="__main__":
    import pickle
    res={}
    for n in map(int,sys.argv[1:]):
        res[n]=export(n)
    pickle.dump(res,open('/home/claude/ell/piecek.pkl','wb'))

# ---------- PieceF export (fast per-state Kronecker check) ----------
def homd_py(U,Z,d,c):
    if not c: return 0
    if len(c)==1: return c[0]*Z**d
    return c[0]*Z**d + U*homd_py(U,Z,d-1,c[1:])

def res_py(n,i,j,a,b,rN,rD,cD,P,absmode=False):
    p=P(i,j,a,b); S=n+1; H=2*n; ni=n-i; nj=n-j; na=1-a; nb=1-b
    f=(lambda w: abs(w)) if absmode else (lambda w: w)
    sg=1 if absmode else -1
    up=lambda w,t: f(w)*(rN*p + sg*rD*t)
    dn=lambda w,t: f(w)*(rD*p + sg*rN*t)
    R=up(ni*((i+j)*S+a*H),P(i+1,j,a,b))+up(nj*((i+j)*S+b*H),P(i,j+1,a,b))
    if a==0: R+=up(i*S+b*H,P(i,j,1,b))
    if b==0: R+=up(j*S+a*H,P(i,j,a,1))
    R+=dn(i*((ni+nj)*S+na*H),P(i-1 if i>0 else 0,j,a,b))+dn(j*((ni+nj)*S+nb*H),P(i,j-1 if j>0 else 0,a,b))
    if a==1: R+=dn(ni*S+nb*H,P(i,j,0,b))
    if b==1: R+=dn(nj*S+na*H,P(i,j,a,0))
    D=n*(a+b)-i-j
    R+= (abs(D) if absmode else -D)*cD*rD
    return R

def export_F(n):
    import pickle
    C=pickle.load(open(f'/home/claude/ell/tcert_n{n}.pkl','rb'))
    out=[]
    for entry in C['cert']:
        kind=entry[0]
        pc,L,inf,k=round_piece(n,C,entry)
        tabI={s:[int(c*L) for c in p] for s,p in pc.tab.items()}
        raw=lambda i,j,a,b: tabI.get((i,j,a,b),[])
        P=lambda i,j,a,b: tabI.get((i,j,a,b),[]) if (i<=n and j<=n and a<=1 and b<=1) else []
        bnd=LE.trim(LE.padd(LE.padd(LE.psc(n,LE.padd(P(1,0,0,0),P(0,1,0,0))),P(0,0,1,0)),P(0,0,0,1)))
        cur=bnd
        for _ in range(pc.bk):
            qq,rem=LE.pdivlin(cur,pc.bc); assert rem==0; cur=qq
        Q=[int(-x) for x in cur]
        a,b,q,d=pc.bx
        mn=bern_min_1d(Q,F(a,q),F(b,q)); assert mn>0
        dQ=int(ceil(1/mn))+1
        Ut=abs(a)+abs(b); Zt=abs(q)*2
        rNt,rDt=(Zt,Ut) if inf else (Ut,Zt); cDt=abs(L)*Zt**3
        Mmax=0
        states=[(i,j,aa,bb) for i in range(n+1) for j in range(n+1) for aa in (0,1) for bb in (0,1) if (i,j,aa,bb) not in ((0,0,0,0),(n,n,1,1))]
        PA=lambda i,j,aa,bb: homd_py(Ut,Zt,3,[abs(x) for x in raw(i,j,aa,bb)])
        for s in states:
            Mmax=max(Mmax,res_py(n,*s,rNt,rDt,cDt,PA,absmode=True))
        w=Mmax.bit_length()+2
        B=2**w; UZ=a+b*B; ZZ=q*(1+B)
        rN,rD=(ZZ,UZ) if inf else (UZ,ZZ); cD=L*ZZ**3
        PZ=lambda i,j,aa,bb: homd_py(UZ,ZZ,3,raw(i,j,aa,bb))
        for s in states:
            K=res_py(n,*s,rN,rD,cD,PZ)
            assert K>=0, (n,kind,s)
            for t in range(5):
                assert 2*((K>>(w*t))&(B-1))<B, (n,kind,s,t)
            assert K < B**5
        rows=[]
        for i in range(n+1):
            rj=[]
            for j in range(n+1):
                rj.append('['+', '.join(lit(tabI[(i,j,aa,bb)]) for aa in (0,1) for bb in (0,1))+']')
            rows.append('['+', '.join(rj)+']')
        out.append('{ inf := %s, bx := ⟨%d, %d, %d, 0⟩, L := %d, w := %d, tab := [%s], bc := %d, bk := %d, bQ := %s, dQ := %d }'%(
            'true' if inf else 'false',a,b,q,L,w,', '.join(rows),pc.bc,pc.bk,lit(Q),dQ))
        print(n,kind,'bits',k,'w',w,flush=True)
    return '['+',\n  '.join(out)+']'

def main_F(ns):
    import pickle
    res={n:export_F(n) for n in ns}
    pickle.dump(res,open('/home/claude/ell/piecef.pkl','wb'))
