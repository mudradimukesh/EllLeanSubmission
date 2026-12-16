"""Exact Phi_G(r) for small graphs via the full 2^N chain (flint), then
Phi0 - Phi_G = (r-1) r^e R(r) / den : report sign pattern of R's coefficients in r."""
from flint import fmpz_mat, fmpq_mat, fmpq, fmpq_poly, fmpz_poly
from ratfun import newton
def phi_poly(adj):
    N=len(adj); full=(1<<N)-1; states=list(range(1,full)); idx={s:k for k,s in enumerate(states)}; T=len(states)
    deg=[len(a) for a in adj]
    xs,Ps,Qs=[],[],[]
    L = 1
    for d in deg: L = L*d//__import__('math').gcd(L,d)
    for r in range(1,T+2):
        M=fmpz_mat(T,T); b=fmpz_mat(T,1)
        for s in states:
            k=idx[s]
            for v in range(N):
                fv = r if (s>>v)&1 else 1
                for u in adj[v]:
                    t=(s|(1<<u)) if (s>>v)&1 else (s&~(1<<u))
                    if t==s: continue
                    w = fv*(L//deg[v])
                    M[k,k]+=w
                    if t==full: b[k,0]+=w
                    elif t!=0: M[k,idx[t]]-=w
        d=M.det(); x=fmpq_mat(M).solve(fmpq_mat(b))
        phi=sum(x[idx[1<<v],0] for v in range(N))/N
        xs.append(r); Qs.append(d); Ps.append(phi*d)
    P=newton(xs,Ps); Q=newton(xs,Qs); g=P.gcd(Q); return P/g, Q/g
def analyse(name, adj):
    N=len(adj); P,Q=phi_poly(adj)
    S=fmpq_poly([1]*N); rN1=fmpq_poly([0]*(N-1)+[1])
    num = rN1*Q - P*S; g=num.gcd(S*Q); num=num/g
    z = num*num.denom()
    zz = fmpz_poly([int(z[k].p) for k in range(z.degree()+1)])
    # strip factors (r-1) and r
    e1=0
    while zz(1)==0: zz,_ = divmod(zz, fmpz_poly([-1,1])); e1+=1
    e0=0
    while zz[0]==0: zz,_ = divmod(zz, fmpz_poly([0,1])); e0+=1
    c=[zz[k] for k in range(zz.degree()+1)]
    if c[-1]<0: c=[-x for x in c]
    print(f"{name:<22} N={N}: (r-1)^{e1} r^{e0} R,  R deg {len(c)-1}: +{sum(x>0 for x in c)} -{sum(x<0 for x in c)}; sign(Phi0-PhiG) at r=2: {'+' if (rN1*Q-P*S)(2)/(S*Q)(2)>0 else '-'}")
def ell(p,q,extra=0):
    m=p+q+extra; N=m+2; adj=[set() for _ in range(N)]
    for u in range(m):
        for v in range(m):
            if u!=v: adj[u].add(v)
    a,b=m,m+1
    for u in range(p): adj[a].add(u); adj[u].add(a)
    for u in range(p,p+q): adj[b].add(u); adj[u].add(b)
    adj[a].add(b); adj[b].add(a)
    return [sorted(x) for x in adj]
def star(k): return [list(range(1,k+1))]+[[0] for _ in range(k)]
def kbip(p,q): return [list(range(p,p+q)) for _ in range(p)]+[list(range(p)) for _ in range(q)]
def cycle(N): return [[(v-1)%N,(v+1)%N] for v in range(N)]
for name,adj in [("ell_6 (2,2)",ell(2,2)),("ell^{1,3}_6",ell(1,3)),("ell^{2,2}_7 (+1 free)",ell(2,2,1)),
                 ("ell^{1,4}_7",ell(1,4)),("ell^{2,3}_7",ell(2,3)),("star K_{1,5}",star(5)),("K_{2,4}",kbip(2,4)),("K_{3,3} (regular)",kbip(3,3))]:
    analyse(name, adj)
