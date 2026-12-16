"""Lumped branching-coalescing dual of Bd on the l-graph l_{2n+2}.
State (i, j, a, b): dual particles in A, in B, on hubs a, b (nonempty).
Particle at x: moves to neighbour y at rate 1/d_y (merges if y occupied); branches into an empty
neighbour y at rate (r-1)/d_y. Degrees: clique 2n, hub n+1.
Phi_l(r) = E_pi |zeta| / N."""
import numpy as np, scipy.sparse as sps, scipy.sparse.linalg as spl
from fractions import Fraction as Fr


def dual_rates(n, r, s):
    """Dict target -> rate from lumped state s (exact Fractions if r is a Fraction)."""
    i, j, a, b = s
    dc, dh = 2 * n, n + 1
    out = {}
    def add(t, w):
        if w and t != s:
            out[t] = out.get(t, 0) + w
    # particles in A (i of them)
    if i:
        add((i - 1, j, a, b), i * (i - 1) * Fr(1, dc))            # move onto occupied A
        add((i - 1, j + 1, a, b), i * (n - j) * Fr(1, dc))        # move onto empty B
        add((i - 1, j, a, b), i * j * Fr(1, dc))                  # move onto occupied B
        add((i - 1, j, 1, b) if a == 0 else (i - 1, j, a, b), i * Fr(1, dh))   # move onto hub a
        add((i + 1, j, a, b), i * (n - i) * (r - 1) * Fr(1, dc))  # branch into empty A
        add((i, j + 1, a, b), i * (n - j) * (r - 1) * Fr(1, dc))  # branch into empty B
        if a == 0:
            add((i, j, 1, b), i * (r - 1) * Fr(1, dh))            # branch into hub a
    if j:
        add((i, j - 1, a, b), j * (j - 1) * Fr(1, dc))
        add((i + 1, j - 1, a, b), j * (n - i) * Fr(1, dc))
        add((i, j - 1, a, b), j * i * Fr(1, dc))
        add((i, j - 1, a, 1) if b == 0 else (i, j - 1, a, b), j * Fr(1, dh))
        add((i, j + 1, a, b), j * (n - j) * (r - 1) * Fr(1, dc))
        add((i + 1, j, a, b), j * (n - i) * (r - 1) * Fr(1, dc))
        if b == 0:
            add((i, j, a, 1), j * (r - 1) * Fr(1, dh))
    if a:
        add((i + 1, j, 0, b), (n - i) * Fr(1, dc))                # move onto empty A
        add((i, j, 0, b), i * Fr(1, dc))                          # move onto occupied A
        add((i, j, 0, 1) if b == 0 else (i, j, 0, b), Fr(1, dh))  # move onto hub b
        add((i + 1, j, a, b), (n - i) * (r - 1) * Fr(1, dc))      # branch into empty A
        if b == 0:
            add((i, j, a, 1), (r - 1) * Fr(1, dh))
    if b:
        add((i, j + 1, a, 0), (n - j) * Fr(1, dc))
        add((i, j, a, 0), j * Fr(1, dc))
        add((i, j, 1, 0) if a == 0 else (i, j, a, 0), Fr(1, dh))
        add((i, j + 1, a, b), (n - j) * (r - 1) * Fr(1, dc))
        if a == 0:
            add((i, j, 1, b), (r - 1) * Fr(1, dh))
    # moves that land on an empty vertex of the same class do not change the lumped state
    out.pop((0, 0, 0, 0), None)
    return out


def states(n):
    return [(i, j, a, b) for i in range(n + 1) for j in range(n + 1) for a in (0, 1) for b in (0, 1)
            if (i, j, a, b) != (0, 0, 0, 0)]


def generator(n, r):
    S = states(n); idx = {s: k for k, s in enumerate(S)}; T = len(S)
    I, J, V = [], [], []
    for s in S:
        tot = 0
        for t, w in dual_rates(n, r, s).items():
            I.append(idx[s]); J.append(idx[t]); V.append(float(w)); tot += float(w)
        I.append(idx[s]); J.append(idx[s]); V.append(-tot)
    return S, idx, sps.csr_matrix((V, (I, J)), shape=(T, T))


def stationary(n, r):
    S, idx, Lm = generator(n, r)
    T = len(S)
    A = sps.vstack([Lm.T, sps.csr_matrix(np.ones((1, T)))]).tocsc()
    b = np.zeros(T + 1); b[-1] = 1
    pi = spl.lsqr(A, b, atol=1e-15, btol=1e-15, iter_lim=200000)[0]
    return S, idx, Lm, pi


if __name__ == "__main__":
    from glimit import gap
    for n in (2, 3, 6, 10):
        for r in (1.5, 3.0):
            S, idx, Lm, pi = stationary(n, Fr(r).limit_denominator(100))
            size = np.array([sum(s) for s in S])
            N = 2 * n + 2
            phi_dual = pi @ size / N
            phi0 = (1 - 1 / r) / (1 - r ** (-N))
            print(f"n={n:<3} r={r}: Phi_l from dual = {phi_dual:.12f};  Phi0 - Phi_l = {phi0 - phi_dual:.6e}"
                  f"  (absorption method: {gap(n, r) / N**2:.6e})")
