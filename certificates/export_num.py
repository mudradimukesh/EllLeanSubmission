import sympy as sp
import weak_symbolic as W
n,i,j=W.n,W.i,W.j
q=3*n**3+22*n**2+51*n+20
Den=4*n**2*(n+1)*(n+3)**2*q
out={}
for a in (0,1):
    for b in (0,1):
        num=sp.expand(sp.cancel(W.x1(i,j,a,b).subs(W.sol)*Den))
        assert sp.denom(sp.together(num))==1
        out[f"{a}{b}"]=sp.sstr(num).replace('**','^')
with open("x1_num.txt","w") as f:
    for k,v in out.items(): f.write(f"{k}: {v}\n")
print({k:len(v) for k,v in out.items()})
