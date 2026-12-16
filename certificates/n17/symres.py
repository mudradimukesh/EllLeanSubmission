import sympy as sp
n,r,i,j=sp.symbols('n r i j')
S=n+1; H=2*n
mons=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
th={}
for h in [(0,0),(1,0),(0,1),(1,1)]:
    for mn in mons: th[(h,mn)]=sp.Symbol(f't{h[0]}{h[1]}_{mn[0]}{mn[1]}')
def P(a,b,ii,jj): return sum(th[((a,b),mn)]*ii**mn[0]*jj**mn[1] for mn in mons)
def residual(a,b):
    R=0
    Ps=P(a,b,i,j)
    ups=[((i+1,j,a,b), i*S*(n-i)+j*S*(n-i)+a*H*(n-i)),
         ((i,j+1,a,b), i*S*(n-j)+j*S*(n-j)+b*H*(n-j))]
    if a==0: ups.append(((i,j,1,b), i*S+b*H))
    if b==0: ups.append(((i,j,a,1), j*S+a*H))
    downs=[((i-1,j,a,b),(n-i)*S*i+(n-j)*S*i+(1-a)*H*i),
           ((i,j-1,a,b),(n-i)*S*j+(n-j)*S*j+(1-b)*H*j)]
    if a==1: downs.append(((i,j,0,b),(n-i)*S+(1-b)*H))
    if b==1: downs.append(((i,j,a,0),(n-j)*S+(1-a)*H))
    for (ii,jj,aa,bb),c1 in ups: R+=c1*(r*Ps-P(aa,bb,ii,jj))
    for (ii,jj,aa,bb),c0 in downs: R+=c0*(Ps-r*P(aa,bb,ii,jj))
    D=(n*a-i)+(n*b-j)
    return sp.expand(R-D)
if __name__=="__main__":
    for h in [(0,0),(1,0),(1,1)]:
        R=residual(*h); p=sp.Poly(R,i,j)
        print(h,'degree in i,j:',p.total_degree(),' monomials:',len(p.terms()))
