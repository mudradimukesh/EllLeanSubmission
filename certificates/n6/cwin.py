from qgrid import q
import numpy as np, math
ns=[30,50,70,100]
for s in [0.25,0.5,1,2,4,8,16]:
    cs=[]
    for n in ns:
        N=2*n+2; r=1+s/N; qc,qh=q(n,r); cs.append(n+qh/qc)
    A=np.array([[1,1/n,1/n**2] for n in ns[1:]]); ext=np.linalg.solve(A,np.array(cs[1:]))[0]
    cand=1-(1-math.exp(-s))/s
    print(f"s={s}: c={['%.4f'%c for c in cs]} extrap {ext:.4f}  cand 1-(1-e^-s)/s={cand:.4f}")
