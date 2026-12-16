from polycert import run
import sys
for n in [5,10,20,30]:
    N=2*n+2
    for r in [1+0.5/N,1+2/N,1+8/N,1.1,10.0,100.0]:
        for d in [2,3]:
            res,true=run(n,r,d,verbose=False)
            print(f"n={n} r={r:.4f} d={d}: status={res.status} bound={res.fun if res.status==0 else None}  true={true:.3e}",flush=True)
