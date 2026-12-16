import sympy as sp
r,i,j,n = sp.symbols("r i j n")
Dr = r**2*(2*r-1)**2*(4*r-3)*(4*r-1)
alpha = 2/(r*(2*r-1)); beta = 2*(3*r-1)/(r**2*(2*r-1)**2)
P0 = -2*(i+j)/(2*r-1)
G1 = -2*(8*i*r**3 - 4*i*r**2 - i*r + 16*j*r**3 - 18*j*r**2 + 5*j*r + 24*r**2 - 24*r + 6)/(r*(2*r - 1)**2*(4*r - 3)*(4*r - 1))
P1 = -2*(16*i**2*r**3 - 30*i**2*r**2 + 17*i**2*r - 3*i**2 + 32*i*j*r**3 - 56*i*j*r**2 + 27*i*j*r - 3*i*j - 16*i*r**3 + 18*i*r**2 - 5*i*r + 16*j**2*r**3 - 30*j**2*r**2 + 17*j**2*r - 3*j**2 - 16*j*r**3 + 18*j*r**2 - 5*j*r)/((2*r - 1)**2*(4*r - 3)*(4*r - 1))
pol=lambda e: sp.expand(sp.cancel(e*Dr))
P0h,P1h,G0h,G1h,K0h = pol(P0),pol(P1),pol(alpha),pol(G1),pol(beta)
for e in (P0h,P1h,G0h,G1h,K0h): assert sp.denom(sp.together(e))==1
F00=lambda ii,jj: n*P0h.subs({i:ii,j:jj},simultaneous=True)+P1h.subs({i:ii,j:jj},simultaneous=True)
F10=lambda ii,jj: n**2*G0h + n*G1h.subs({i:ii,j:jj},simultaneous=True)
F11=lambda ii,jj: n**2*K0h
def Fh(ii,jj,a,b):
    return {(0,0):F00(ii,jj),(1,0):F10(ii,jj),(0,1):F10(jj,ii),(1,1):F11(ii,jj)}[(a,b)]
def Rgen(a,b):
    t=0
    t+= r*((i*(n+1)+j*(n+1)+a*(2*n))*(n-i))*(r*Fh(i+1,j,a,b)-r**2*Fh(i,j,a,b))
    t+= r*((i*(n+1)+j*(n+1)+b*(2*n))*(n-j))*(r*Fh(i,j+1,a,b)-r**2*Fh(i,j,a,b))
    if a==0: t+= r*((i*(n+1)+b*(2*n)))*(r**2*Fh(i,j,1,b)-r**2*Fh(i,j,a,b))
    if b==0: t+= r*((j*(n+1)+a*(2*n)))*(r**2*Fh(i,j,a,1)-r**2*Fh(i,j,a,b))
    t+= (((n-i)*(n+1)+(n-j)*(n+1)+(1-a)*(2*n))*i)*(r**3*Fh(i-1,j,a,b)-r**2*Fh(i,j,a,b))
    t+= (((n-i)*(n+1)+(n-j)*(n+1)+(1-b)*(2*n))*j)*(r**3*Fh(i,j-1,a,b)-r**2*Fh(i,j,a,b))
    if a==1: t+= (((n-i)*(n+1)+(1-b)*(2*n)))*(r**2*Fh(i,j,0,b)-r**2*Fh(i,j,a,b))
    if b==1: t+= (((n-j)*(n+1)+(1-a)*(2*n)))*(r**2*Fh(i,j,a,0)-r**2*Fh(i,j,a,b))
    D=(n*a-i)+(n*b-j)
    t+= 2*n**2*(n+1)*Dr*r**(2-a-b)*D
    return sp.Poly(sp.expand(t), n)
out={}
for (a,b),maxdeg in (((0,0),1),((1,0),2),((1,1),3)):
    R=Rgen(a,b); print((a,b),"degree in n:",R.degree(),"(claim <=",maxdeg,")")
    assert R.degree()<=maxdeg
    out[(a,b)]=[sp.sstr(sp.expand(R.coeff_monomial(n**k))).replace('**','^') for k in range(maxdeg+1)]
lean=lambda e: sp.sstr(e).replace('**','^')
import json
json.dump({"P0h":lean(P0h),"P1h":lean(P1h),"G0h":lean(G0h),"G1h":lean(G1h),"K0h":lean(K0h),"Dr":lean(sp.expand(Dr)),
           "R":{f"{a}{b}":v for (a,b),v in out.items()}}, open("next_lean.json","w"))
print({k:[len(x) for x in v] for k,v in json.load(open("next_lean.json"))["R"].items()})
