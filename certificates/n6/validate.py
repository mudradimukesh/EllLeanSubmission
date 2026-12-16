"""Check the reduced chain against the full 2^N-state chain at exact rational r."""
import sys
from fractions import Fraction
from flint import fmpq_mat, fmpq
from chain import transitions, initial_weights, ell_adjacency, phi0


def solve_reduced(n, r):
    tr = transitions(n)
    states = sorted(tr)
    idx = {s: k for k, s in enumerate(states)}
    T = len(states)
    M = fmpq_mat(T, T)
    rhs = fmpq_mat(T, 1)
    full = (n, n, 1, 1)
    for s, lst in tr.items():
        k = idx[s]
        tot = fmpq(0)
        for t, c0, c1 in lst:
            wt = fmpq(c0) + fmpq(c1) * r
            tot += wt
            if t == full:
                rhs[k, 0] += wt
            elif t in idx:
                M[k, idx[t]] -= wt
        M[k, k] += tot
    x = M.solve(rhs)
    q = initial_weights(n)
    return sum(fmpq(v.numerator, v.denominator) * x[idx[s], 0] for s, v in q.items())


def solve_full(adj, r):
    N = len(adj)
    full = (1 << N) - 1
    states = list(range(1, full))
    idx = {s: k for k, s in enumerate(states)}
    T = len(states)
    M = fmpq_mat(T, T)
    rhs = fmpq_mat(T, 1)
    for s in states:
        k = idx[s]
        for v in range(N):
            fv = r if (s >> v) & 1 else fmpq(1)
            d = len(adj[v])
            for u in adj[v]:
                # offspring of v replaces u
                t = (s | (1 << u)) if (s >> v) & 1 else (s & ~(1 << u))
                if t == s:
                    continue
                wt = fv / d
                M[k, k] += wt
                if t == full:
                    rhs[k, 0] += wt
                elif t != 0:
                    M[k, idx[t]] -= wt
    x = M.solve(rhs)
    return sum(x[idx[1 << v], 0] for v in range(N)) / N


if __name__ == "__main__":
    for n in (2, 3, 4):
        for r in (fmpq(2), fmpq(3, 2), fmpq(7, 5)):
            red = solve_reduced(n, r)
            ful = solve_full(ell_adjacency(n), r)
            p0 = phi0(Fraction(int(r.p), int(r.q)), 2 * n + 2)
            print(f"N={2*n+2} r={r}: reduced==full {red == ful}; "
                  f"phi0-phi = {float(fmpq(p0.numerator, p0.denominator) - red):.3e}")
        sys.stdout.flush()
