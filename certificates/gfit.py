import numpy as np
from glimit import gap
from fractions import Fraction
ns=[40,80,160,320]
rs=[1.2,1.25,1.5,1.75,2.0,2.5,3.0,4.0,5.0,7.0]
G={}
for r in rs:
    vals=[gap(n,r) for n in ns]
    A=np.array([[1,1/n,1/n**2,1/n**3] for n in ns]); sol=np.linalg.solve(A,np.array(vals))
    G[r]=sol[0]
    print(f"r={r}: g~{sol[0]:.7f}  closest frac {Fraction(sol[0]).limit_denominator(500)}", flush=True)
np.save("gvals.npy", np.array([[r,G[r]] for r in rs]))
