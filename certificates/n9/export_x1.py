# Re-run the symbolic solve and print x1 for each hub configuration as Lean terms.
import sympy as sp, re
import weak_symbolic as W   # executes the solve (prints its summary)
n,i,j = W.n, W.i, W.j
def lean(expr):
    s = sp.sstr(sp.factor(expr))
    s = s.replace('**','^')
    return s
out=[]
for a in (0,1):
    for b in (0,1):
        poly = sp.Poly(sp.together(W.x1(i,j,a,b).subs(W.sol)), i, j)
        terms=[]
        for (p,q),c in zip(poly.monoms(), poly.coeffs()):
            c=sp.factor(sp.simplify(c))
            mon = "".join([f" * i^{p}" if p>1 else (" * i" if p==1 else ""), f" * j^{q}" if q>1 else (" * j" if q==1 else "")])
            terms.append(f"({lean(c)}){mon}")
        out.append((a,b," + ".join(terms)))
with open("x1_lean.txt","w") as f:
    for a,b,t in out: f.write(f"{a}{b}: {t}\n")
for a,b,t in out: print(f"(a,b)=({a},{b}) terms: {t.count(' + ')+1}, length {len(t)}")
