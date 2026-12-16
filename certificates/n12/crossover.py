import numpy as np
from glimit import gap   # returns N^2 (Phi0 - Phil) at (n, r)
ss=[0.25,0.5,1,2,4,8,16]
ns=[20,40,80,160]
print("s      " + "  ".join(f"N={2*n+2:<5}" for n in ns) + "   extrap(G/s)")
G={}
for s in ss:
    vals=[]
    for n in ns:
        N=2*n+2; r=1+s/N
        vals.append(gap(n,r)*N/s)          # N^3 gap / s
    A=np.array([[1,1/(2*n+2),1/(2*n+2)**2] for n in ns[1:]]); sol=np.linalg.solve(A,np.array(vals[1:]))
    G[s]=sol[0]
    print(f"{s:<6} "+"  ".join(f"{v:8.5f}" for v in vals)+f"   {sol[0]:.5f}", flush=True)
np.save("Gs.npy", np.array([[s,G[s]] for s in ss]))
