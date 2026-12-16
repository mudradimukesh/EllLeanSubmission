"""Residual rho of the Lean-verified ansatz, and exact E_unif ∫ |rho| dt by linear solves."""
import json, numpy as np, scipy.sparse as sps, scipy.sparse.linalg as spl, sympy as sp
from certify import lumped_system
d=json.load(open("next_lean.json"))
r_,i_,j_,n_=sp.symbols("r i j n")
def _p(cs): return sum(sp.sympify(c)*n_**k for k,c in enumerate(cs))
RES={k:sp.lambdify((n_,i_,j_,r_),_p(v),"numpy") for k,v in d["R"].items()}
Dr=sp.lambdify(r_,sp.sympify(d["Dr"]))
def rho(n,r,s):
    i,j,a,b=s
    if (a,b)==(0,1): i,j,a,b=j,i,1,0
    key=f"{a}{b}"; Z=i+j
    return r**(-Z)*RES[key](n,i,j,r)/(2*n**2*(n+1)*Dr(r)*r**2)
def occupation_integral(n,r,phi):
    """E_S ∫ phi(S_t) dt (real time) for all lumped states; returns dict."""
    reps, rows, levels, cvec = lumped_system(n)
    idx={s:k for k,s in enumerate(reps)}; T=len(reps)
    I=[];J=[];V=[]; b=np.zeros(T)
    for s in reps:
        offs,_=rows[s]; k=idx[s]
        for t,(a0,a1) in offs.items(): I.append(k); J.append(idx[t]); V.append(a0+a1*r)
        b[k]=2*n*(n+1)*phi(s)
    x=spl.spsolve(sps.csr_matrix((V,(I,J)),shape=(T,T)).tocsc(), b)
    return x, idx
def unif(n,x,idx):
    return (n*x[idx[(0,1,0,0)]] + x[idx[(0,0,0,1)]])/(n+1)
