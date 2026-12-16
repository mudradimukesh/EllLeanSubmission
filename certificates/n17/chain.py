"""Exact Birth-death Moran chain on the l-graph l_{2n+2}, reduced by symmetry.

State (i, j, a, b): i mutants in A, j in B, a/b in {0,1} for the hub vertices.
Transition weights are scaled by 2n(n+1) so that each is an integer polynomial
c0 + c1*r (residents reproduce with weight 1, mutants with weight r).
"""
from fractions import Fraction


def transitions(n):
    """Return {state: [(target, c0, c1), ...]} for all non-absorbing states."""
    S = n + 1          # scale factor for A/B reproducers (1/(2n) * 2n(n+1))
    H = 2 * n          # scale factor for hub reproducers (1/(n+1) * 2n(n+1))
    out = {}
    for i in range(n + 1):
        for j in range(n + 1):
            for a in (0, 1):
                for b in (0, 1):
                    s = (i, j, a, b)
                    if s == (0, 0, 0, 0) or s == (n, n, 1, 1):
                        continue
                    w = {}

                    def add(t, c0, c1):
                        if c0 == 0 and c1 == 0:
                            return
                        p = w.get(t, (0, 0))
                        w[t] = (p[0] + c0, p[1] + c1)

                    # mutant reproductions (weight r)
                    add((i + 1, j, a, b), 0, i * S * (n - i) + j * S * (n - i) + a * H * (n - i))
                    add((i, j + 1, a, b), 0, i * S * (n - j) + j * S * (n - j) + b * H * (n - j))
                    add((i, j, 1, b), 0, (1 - a) * (i * S + b * H))
                    add((i, j, a, 1), 0, (1 - b) * (j * S + a * H))
                    # resident reproductions (weight 1)
                    add((i - 1, j, a, b), (n - i) * S * i + (n - j) * S * i + (1 - a) * H * i, 0)
                    add((i, j - 1, a, b), (n - i) * S * j + (n - j) * S * j + (1 - b) * H * j, 0)
                    add((i, j, 0, b), a * ((n - i) * S + (1 - b) * H), 0)
                    add((i, j, a, 0), b * ((n - j) * S + (1 - a) * H), 0)
                    out[s] = [(t, c0, c1) for t, (c0, c1) in w.items()]
    return out


def initial_weights(n):
    """Uniform initialisation: Phi = sum_s q_s x_s with q_s summing to 1."""
    N = 2 * n + 2
    return {(1, 0, 0, 0): Fraction(n, N), (0, 1, 0, 0): Fraction(n, N),
            (0, 0, 1, 0): Fraction(1, N), (0, 0, 0, 1): Fraction(1, N)}


def phi0(r, N):
    r = Fraction(r)
    return (1 - 1 / r) / (1 - r ** (-N))


def ell_adjacency(n):
    """Vertices 0..n-1 = A, n..2n-1 = B, 2n = a, 2n+1 = b."""
    N = 2 * n + 2
    adj = [set() for _ in range(N)]
    for u in range(2 * n):
        for v in range(2 * n):
            if u != v:
                adj[u].add(v)
    a, b = 2 * n, 2 * n + 1
    for u in range(n):
        adj[a].add(u); adj[u].add(a)
    for u in range(n, 2 * n):
        adj[b].add(u); adj[u].add(b)
    adj[a].add(b); adj[b].add(a)
    return [sorted(x) for x in adj]
