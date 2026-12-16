"""Strong-selection expansion (u = 1/r -> 0) of 1 - Phi for Bd with uniform start.

Temperature T_v = sum_{w~v} 1/d_w.  From a single mutant at v the embedded chain
has growth rate 1 and death rate u*T_v, so P(first event is death) = u T_v - u^2 T_v^2 + O(u^3).
Otherwise the mutant spreads to a neighbour w (prob 1/d_v each, to first order);
from the pair {v,w} extinction is O(u^2): growth rate G = 2 - [v~w](1/d_v + 1/d_w),
death of v at rate u (T_v - 1/d_w), of w at rate u (T_w - 1/d_v), then the survivor
dies first w.p. u T.  From >= 3 mutants extinction is O(u^3).  Hence
  1 - Phi = u * (1/N) sum_v T_v  +  u^2 c2 + O(u^3),   (1/N) sum_v T_v = 1,
  c2 = (1/N) sum_v [ -T_v^2 + (1/d_v) sum_{w~v} ((T_v - 1/d_w) T_w + (T_w - 1/d_v) T_v) / G(v,w) ].
For the well-mixed population 1 - Phi_0 = u - u^N + ..., so Phi_0 - Phi = c2 u^2 + O(u^3)."""
import sympy as sp
from fractions import Fraction as Fr


def c2_graph(adj):
    N = len(adj)
    d = [len(a) for a in adj]
    T = [sum(Fr(1, d[w]) for w in adj[v]) for v in range(N)]
    tot = Fr(0)
    for v in range(N):
        s = -T[v] ** 2
        for w in adj[v]:
            G = 2 - Fr(1, d[v]) - Fr(1, d[w])
            s += Fr(1, d[v]) * ((T[v] - Fr(1, d[w])) * T[w] + (T[w] - Fr(1, d[v])) * T[v]) / G
        tot += s
    return tot / N


def c2_ell_symbolic():
    n = sp.symbols("n", positive=True)
    dc, dh = 2 * n, n + 1
    Tc = (2 * n - 1) / dc + 1 / dh          # clique vertex: 2n-1 clique nbrs + 1 hub
    Th = n / dc + 1 / dh                    # hub: n clique nbrs + other hub
    G = lambda d1, d2: 2 - 1 / d1 - 1 / d2
    term = lambda Tv, dv, Tw, dw: (1 / dv) * ((Tv - 1 / dw) * Tw + (Tw - 1 / dv) * Tv) / G(dv, dw)
    # clique vertex v: 2n-1 clique neighbours, 1 hub neighbour
    sc = -Tc ** 2 + (2 * n - 1) * term(Tc, dc, Tc, dc) + term(Tc, dc, Th, dh)
    # hub: n clique neighbours, 1 hub neighbour
    sh = -Th ** 2 + n * term(Th, dh, Tc, dc) + term(Th, dh, Th, dh)
    N = 2 * n + 2
    return n, sp.factor(sp.simplify((2 * n * sc + 2 * sh) / N))


if __name__ == "__main__":
    import sys
    sys.path.insert(0, ".")
    from chain import ell_adjacency
    n, c2 = c2_ell_symbolic()
    print("c2(n) for l-graphs =", c2)
    for k in (2, 3, 7):
        print(f"  n={k}: symbolic {c2.subs(n, k)}  vs direct graph formula {c2_graph(ell_adjacency(k))}")
    # sanity: complete graph must give c2 = 0
    for N in (4, 7):
        adj = [[w for w in range(N) if w != v] for v in range(N)]
        print(f"  complete K{N}: c2 = {c2_graph(adj)}")
