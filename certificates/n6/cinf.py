from qgrid import q
import numpy as np
rs=[1.1,1.2,1.3,1.5,2,3,5,10,30]
ns=[40,60,80,100]
out=[]
for r in rs:
    cs=[]
    for n in ns:
        qc,qh=q(n,r); cs.append(n+qh/qc)
    A=np.array([[1,1/n,1/n**2] for n in ns[1:]]); sol=np.linalg.solve(A,np.array(cs[1:]))
    g=12*(r-1)/(r*(4*r-1)*(4*r-3))
    out.append((r,sol[0]))
    print(f"r={r}: c(n)={['%.5f'%c for c in cs]}  c_inf~{sol[0]:.5f}   c_inf*r={sol[0]*r:.4f}  g(r)={g:.5f} ratio c/g={sol[0]/g:.4f}")
