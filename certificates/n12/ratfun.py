"""Exact rational function Phi_l(r) = P(r)/Q(r) via evaluation at integer r and
interpolation; then the numerator of Phi0 - Phi_l in t = r - 1."""
import sys, time
from flint import fmpz_mat, fmpq_mat, fmpq, fmpz_poly, fmpq_poly, fmpz
from chain import transitions, initial_weights


def build(n):
    tr = transitions(n)
    # A<->B, a<->b symmetry: (i,j,a,b) ~ (j,i,b,a); x is invariant under it.
    def canon(s):
        t = (s[1], s[0], s[3], s[2])
        return min(s, t)
    full = (n, n, 1, 1)
    reps = sorted({canon(s) for s in tr})
    idx = {s: k for k, s in enumerate(reps)}
    rows = []
    for s in reps:
        lst = tr[s]
        diag = [0, 0]
        offs = {}
        rhs = [0, 0]
        for t, c0, c1 in lst:
            diag[0] += c0; diag[1] += c1
            if t == full:
                rhs[0] += c0; rhs[1] += c1
            elif t != (0, 0, 0, 0):
                k = idx[canon(t)]
                o = offs.get(k, [0, 0]); o[0] -= c0; o[1] -= c1; offs[k] = o
        k0 = idx[s]
        o = offs.get(k0, [0, 0]); o[0] += diag[0]; o[1] += diag[1]; offs[k0] = o
        rows.append((offs, rhs))
    return reps, idx, rows


def eval_system(rows, T, r):
    M = fmpz_mat(T, T)
    b = fmpz_mat(T, 1)
    for k, (offs, rhs) in enumerate(rows):
        for c, (c0, c1) in offs.items():
            M[k, c] = c0 + c1 * r
        b[k, 0] = rhs[0] + rhs[1] * r
    return M, b


def interpolate(xs, ys):
    """Exact Lagrange/Newton interpolation over Q; returns fmpq_poly."""
    return fmpq_poly.interpolate(xs, ys) if hasattr(fmpq_poly, "interpolate") else newton(xs, ys)


def newton(xs, ys):
    n = len(xs)
    coef = [fmpq(y) for y in ys]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    p = fmpq_poly([coef[-1]])
    for i in range(n - 2, -1, -1):
        p = p * fmpq_poly([-xs[i], 1]) + coef[i]
    return p


def phi_rational(n):
    reps, idx, rows = build(n)
    T = len(reps)
    q = initial_weights(n)
    # weights on canonical reps: (1,0,0,0) and (0,1,0,0) share a rep, likewise hubs
    N = 2 * n + 2
    xs, Ps, Qs = [], [], []
    for r in range(1, T + 2):
        M, b = eval_system(rows, T, r)
        d = M.det()
        x = fmpq_mat(M).solve(fmpq_mat(b))
        phi = (2 * n * x[idx[(0, 1, 0, 0)], 0] + 2 * x[idx[(0, 0, 0, 1)], 0]) / N
        xs.append(r); Qs.append(d); Ps.append(phi * d)
    P = newton(xs, Ps); Q = newton(xs, Qs)
    g = P.gcd(Q)
    P, Q = P / g, Q / g
    return P, Q, T


def numerator_gap(n, P, Q):
    """Numerator (in t = r-1) of Phi0 - P/Q, as fmpz_poly, with Q's sign fixed."""
    N = 2 * n + 2
    S = fmpq_poly([1] * N)                     # 1 + r + ... + r^{N-1}
    rN1 = fmpq_poly([0] * (N - 1) + [1])       # r^{N-1}
    num = rN1 * Q - P * S                      # (Phi0 - Phi) = num / (S Q)
    den = S * Q
    g = num.gcd(den)
    num, den = num / g, den / g
    shift = lambda p: p(fmpq_poly([1, 1]))     # r -> 1 + t
    return shift(num), shift(den)


if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        t0 = time.time()
        P, Q, T = phi_rational(n)
        num, den = numerator_gap(n, P, Q)
        cn = [num[k] for k in range(num.degree() + 1)]
        cd = [den[k] for k in range(den.degree() + 1)]
        low = next(k for k, c in enumerate(cn) if c != 0)
        sgn_n = {c > 0 for c in cn if c != 0}
        sgn_d = {c > 0 for c in cd if c != 0}
        print(f"N={2*n+2} T={T} degP={P.degree()} degQ={Q.degree()} "
              f"num deg {num.degree()} (t^{low} lowest) signs num {sgn_n} den {sgn_d} "
              f"[{time.time()-t0:.1f}s]", flush=True)
