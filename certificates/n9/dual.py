"""Branching-coalescing dual of Bd: stationary E|zeta|/N should equal Phi_G(r)."""
import numpy as np
from chain import ell_adjacency
from validate import solve_full
from flint import fmpq
def dual_stationary_mean(adj, r):
    N=len(adj); deg=[len(a) for a in adj]
    states=list(range(1,1<<N)); idx={s:k for k,s in enumerate(states)}; T=len(states)
    Qm=np.zeros((T,T))
    for s in states:
        k=idx[s]
        for x in range(N):
            if not (s>>x)&1: continue
            for y in adj[x]:
                # move x -> y at rate 1/d_y  (merge if y occupied)
                t=(s & ~(1<<x)) | (1<<y)
                if t!=s: Qm[k,idx[t]]+=1/deg[y]
                # branch into y at rate (r-1)/d_y
                if not (s>>y)&1:
                    t2=s|(1<<y); Qm[k,idx[t2]]+=(r-1)/deg[y]
        Qm[k,k]=-Qm[k].sum()
    A=np.vstack([Qm.T, np.ones(T)]); b=np.zeros(T+1); b[-1]=1
    pi=np.linalg.lstsq(A,b,rcond=None)[0]
    sizes=np.array([bin(s).count("1") for s in states])
    return pi@sizes/N
for n in (2,3):
    adj=ell_adjacency(n)
    for r in (1.5,2.0,4.0):
        dm=dual_stationary_mean(adj,r)
        phi=float(solve_full(adj, fmpq(int(r*2),2)))
        print(f"n={n} r={r}: dual E|zeta|/N = {dm:.12f}   Phi_l (exact) = {phi:.12f}   diff {dm-phi:+.1e}")
