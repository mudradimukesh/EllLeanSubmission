"""Certify that the l-graph l_{2n+2} suppresses selection under Birth-death updating.

Pure Python 3 + NumPy (no floating point is used for anything that matters).

Method
------
1.  Exact symmetry-reduced chain.  States (i, j, a, b): i mutants in A, j in B,
    hub bits a, b.  Folding by the automorphism A<->B, a<->b gives the lumped
    chain on orbits; x_s (fixation probability from s) solves M(r) x = beta(r),
    where every entry of M and beta is an integer polynomial c0 + c1*r
    (weights scaled by 2n(n+1)).  Phi_l(r) = c.x / N with c = (2n at orbit
    {(1,0,0,0),(0,1,0,0)}, 2 at orbit {(0,0,1,0),(0,0,0,1)}).
2.  By Cramer's rule  Phi_l = P(r) / (N Q(r))  with  Q = det M,  P = c^T adj(M) beta,
    integer polynomials of degree <= T (T = number of orbits).
3.  Q and P are computed exactly by multi-modular evaluation/interpolation:
    for each prime p, M(r) is block-tridiagonal by level (total mutant count),
    so det and c^T M^{-1} beta are computed for r = 0..T by block LU mod p,
    vectorised over r.  If any pivot block is singular mod p, the prime is
    discarded (block LU over F_p is then never used).  Values are interpolated
    to coefficient vectors mod p and combined by CRT.  Enough primes are used
    that their product exceeds 2*B, where B is a Hadamard bound on every
    coefficient (|coef_k| <= max_{|r|=1} |det| <= prod of row 2-norms of |c0|+|c1|).
4.  Phi_0 - Phi_l = (N r^{N-1} Q - P S) / (N Q S),  S = 1 + r + ... + r^{N-1}.
    After r = 1 + t, if every coefficient of numerator and denominator is >= 0,
    the numerator has zero constant term and some positive coefficient, and the
    denominator has a positive constant term, then Phi_0 - Phi_l > 0 for all t > 0,
    i.e. for all r > 1.  This is the accepted coefficient-positivity certificate.
"""
import math
import sys
import time
import numpy as np


# ---------------------------------------------------------------- chain ----
def transitions(n):
    S, H = n + 1, 2 * n
    out = {}
    for i in range(n + 1):
        for j in range(n + 1):
            for a in (0, 1):
                for b in (0, 1):
                    s = (i, j, a, b)
                    if s in ((0, 0, 0, 0), (n, n, 1, 1)):
                        continue
                    w = {}

                    def add(t, c0, c1):
                        if c0 or c1:
                            p = w.get(t, (0, 0))
                            w[t] = (p[0] + c0, p[1] + c1)
                    add((i + 1, j, a, b), 0, (i * S + j * S + a * H) * (n - i))
                    add((i, j + 1, a, b), 0, (i * S + j * S + b * H) * (n - j))
                    add((i, j, 1, b), 0, (1 - a) * (i * S + b * H))
                    add((i, j, a, 1), 0, (1 - b) * (j * S + a * H))
                    add((i - 1, j, a, b), ((n - i) * S + (n - j) * S + (1 - a) * H) * i, 0)
                    add((i, j - 1, a, b), ((n - i) * S + (n - j) * S + (1 - b) * H) * j, 0)
                    add((i, j, 0, b), a * ((n - i) * S + (1 - b) * H), 0)
                    add((i, j, a, 0), b * ((n - j) * S + (1 - a) * H), 0)
                    out[s] = w
    return out


def canon(s):
    return min(s, (s[1], s[0], s[3], s[2]))


def lumped_system(n):
    """Return levels -> list of orbit reps, and sparse rows {rep: ({col: (c0,c1)}, (b0,b1))}."""
    tr = transitions(n)
    full = (n, n, 1, 1)
    reps = sorted({canon(s) for s in tr})
    rows = {}
    for s in reps:
        offs, rhs = {}, [0, 0]
        d0 = d1 = 0
        for t, (c0, c1) in tr[s].items():
            d0 += c0; d1 += c1
            if t == full:
                rhs[0] += c0; rhs[1] += c1
            elif t != (0, 0, 0, 0):
                k = canon(t)
                o = offs.get(k, (0, 0)); offs[k] = (o[0] - c0, o[1] - c1)
        o = offs.get(s, (0, 0)); offs[s] = (o[0] + d0, o[1] + d1)
        rows[s] = (offs, tuple(rhs))
    N = 2 * n + 2
    levels = [[] for _ in range(N + 1)]
    for s in reps:
        levels[sum(s)].append(s)
    cvec = {canon((0, 1, 0, 0)): 2 * n, canon((0, 0, 0, 1)): 2}
    return reps, rows, levels, cvec


def hadamard_squares(reps, rows, cvec):
    """Exact integers HQ, HP with B_Q^2 <= HQ and B_P^2 <= HP, where B bounds every
    coefficient of Q = det M and P = c^T adj(M) beta = -det [[M, beta], [c^T, 0]].
    (Cauchy: |coef_k| <= max_{|r|=1}|det|; Hadamard: |det| <= prod of row 2-norms;
    on |r|=1 each entry |c0 + c1 r| <= |c0| + |c1|.)"""
    HQ = HP = 1
    for s in reps:
        offs, (b0, b1) = rows[s]
        sq = sum((abs(c0) + abs(c1)) ** 2 for c0, c1 in offs.values())
        HQ *= sq
        HP *= sq + (abs(b0) + abs(b1)) ** 2
    HP *= sum(v * v for v in cvec.values())
    return HQ, HP


# ------------------------------------------------------- modular kernels ---
def primes_below(start):
    """Yield primes below start, descending (deterministic Miller-Rabin for < 3.3e24)."""
    def is_prime(m):
        if m < 2 or m % 2 == 0:
            return m == 2
        d, s = m - 1, 0
        while d % 2 == 0:
            d //= 2; s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
            x = pow(a, d, m)
            if x in (1, m - 1) or a % m == 0:
                continue
            for _ in range(s - 1):
                x = x * x % m
                if x == m - 1:
                    break
            else:
                return False
        return True
    p = start
    while True:
        p -= 1
        if is_prime(p):
            yield p


def inv_mod(x, p):
    """Vectorised inverse mod p via Fermat (x must be nonzero mod p)."""
    result = np.ones_like(x)
    base = x % p
    e = p - 2
    while e:
        if e & 1:
            result = result * base % p
        base = base * base % p
        e >>= 1
    return result


def batched_solve(A, Bm, p):
    """Solve A X = Bm mod p for a batch (A: (R,k,k), Bm: (R,k,m)) by Gaussian
    elimination without row exchanges.  Returns (X, det A mod p), or None if a
    zero pivot occurs for any batch member (the caller then discards this prime;
    no result from it is used)."""
    R, k, _ = A.shape
    m = Bm.shape[2]
    W = np.concatenate([A, Bm], axis=2) % p
    det = np.ones(R, dtype=np.int64)
    for c in range(k):
        pv = W[:, c, c].copy()
        if not pv.all():
            return None
        det = det * pv % p
        W[:, c, c:] = W[:, c, c:] * inv_mod(pv, p)[:, None] % p
        if c + 1 < k:
            W[:, c + 1:, c:] = (W[:, c + 1:, c:]
                                - W[:, c + 1:, c:c + 1] * W[:, c:c + 1, c:]) % p
    # back substitution on the unit upper-triangular system
    X = np.empty((R, k, m), dtype=np.int64)
    for i in range(k - 1, -1, -1):
        if i == k - 1:
            X[:, i] = W[:, i, k:]
        else:
            X[:, i] = (W[:, i, k:] - np.einsum("rj,rjm->rm", W[:, i, i + 1:k], X[:, i + 1:])) % p
    return X, det


def matmul_mod(X, Y, p):
    return np.matmul(X, Y) % p          # entries < p, inner dim * p^2 < 2^63


def integer_blocks(n, levels, rows):
    """Integer coefficient blocks (C0, C1) of M between levels m and m' (|m-m'|<=1)."""
    N = 2 * n + 2
    pos = {}
    for m in range(1, N):
        for k, s in enumerate(levels[m]):
            pos[s] = (m, k)
    blocks = {}
    for m in range(1, N):
        for mp in (m - 1, m, m + 1):
            if 1 <= mp <= N - 1:
                C0 = np.zeros((len(levels[m]), len(levels[mp])), dtype=np.int64)
                C1 = np.zeros_like(C0)
                blocks[(m, mp)] = (C0, C1)
        for a, s in enumerate(levels[m]):
            for t, (c0, c1) in rows[s][0].items():
                mt, kt = pos[t]
                assert abs(mt - m) <= 1, "chain is not level-tridiagonal"
                C0b, C1b = blocks[(m, mt)]
                C0b[a, kt] = c0; C1b[a, kt] = c1
    return pos, blocks


def evaluate_mod_p(n, levels, rows, cvec, p, rvals, pre):
    """Return (Q(r) mod p, P(r) mod p) for all r in rvals, or None."""
    N = 2 * n + 2
    R = len(rvals)
    r = np.asarray(rvals, dtype=np.int64) % p
    pos, blocks = pre

    def block(m, mp):
        C0, C1 = blocks[(m, mp)]
        return (C0[None] % p + (C1[None] % p) * r[:, None, None]) % p

    Qv = np.ones(R, dtype=np.int64)
    G, h = None, None
    Gs, hs = [], []
    for m in range(1, N):
        b = len(levels[m])
        D = block(m, m)
        rhs = np.zeros((R, b, 1), dtype=np.int64)
        for a, s in enumerate(levels[m]):
            b0, b1 = rows[s][1]
            rhs[:, a, 0] = (b0 % p + (b1 % p) * r) % p
        if m > 1:
            L = block(m, m - 1)
            D = (D - matmul_mod(L, G, p)) % p
            rhs = (rhs - matmul_mod(L, h, p)) % p
        U = block(m, m + 1) if m < N - 1 else np.zeros((R, b, 0), dtype=np.int64)
        res = batched_solve(D, np.concatenate([U, rhs], axis=2), p)
        if res is None:
            return None
        X, d = res
        Qv = Qv * d % p
        G, h = X[:, :, :U.shape[2]], X[:, :, U.shape[2]:]
        Gs.append(G); hs.append(h)
    # back substitution: x_{N-1} = h_{N-1}, x_m = h_m - G_m x_{m+1}
    x = hs[-1]
    for m in range(N - 2, 0, -1):
        x = (hs[m - 1] - matmul_mod(Gs[m - 1], x, p)) % p
    cx = np.zeros(R, dtype=np.int64)
    for s, cval in cvec.items():
        m, k = pos[s]
        assert m == 1
        cx = (cx + cval * x[:, k, 0]) % p
    Pv = Qv * cx % p
    return Qv, Pv


def interp_consecutive(vals, p):
    """Coefficients (mod p) of the degree<=len-1 polynomial through (k, vals[k]), k=0..len-1."""
    n = len(vals)
    c = np.array(vals, dtype=np.int64) % p
    invs = inv_mod(np.arange(1, n, dtype=np.int64), p)
    for j in range(1, n):
        c[j:] = (c[j:] - c[j - 1:-1]) * invs[j - 1] % p
    poly = np.zeros(n, dtype=np.int64)
    poly[0] = c[-1]
    deg = 0
    for i in range(n - 2, -1, -1):
        # poly = poly * (x - i) + c[i]
        new = np.zeros(n, dtype=np.int64)
        new[1:deg + 2] = poly[:deg + 1]
        new[:deg + 1] = (new[:deg + 1] - i * poly[:deg + 1]) % p
        new[0] = (new[0] + c[i]) % p
        poly = new % p
        deg += 1
    return poly


def crt_signed(residues, primes):
    """Combine residue vectors into signed Python ints (symmetric range)."""
    M = 1
    vals = [0] * len(residues[0])
    for res, p in zip(residues, primes):
        inv = pow(M % p, -1, p)
        for k in range(len(vals)):
            t = (int(res[k]) - vals[k]) * inv % p
            vals[k] += M * t
        M *= p
    half = M // 2
    return [v - M if v > half else v for v in vals], M


# ------------------------------------------------------------ polynomials ---
def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def psub(a, b):
    n = max(len(a), len(b))
    return [(a[k] if k < len(a) else 0) - (b[k] if k < len(b) else 0) for k in range(n)]


def taylor_shift_1(a):
    """Coefficients of a(1 + t)."""
    a = list(a)
    n = len(a)
    for i in range(n):
        for k in range(n - 2, i - 1, -1):
            a[k] += a[k + 1]
    return a


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


# ---------------------------------------------------------------- driver ---
def certify(n, log=print):
    N = 2 * n + 2
    t0 = time.time()
    reps, rows, levels, cvec = lumped_system(n)
    T = len(reps)
    HQ, HP = hadamard_squares(reps, rows, cvec)
    H = max(HQ, HP)                                   # need (prod p)^2 > 4 H  =>  prod p > 2B
    rvals = list(range(T + 1))                        # deg Q, deg P <= T
    pre = integer_blocks(n, levels, rows)
    primes, Qres, Pres = [], [], []
    modulus = 1
    cand = primes_below(1 << 28)
    while modulus * modulus <= 4 * H:
        p = next(cand)
        out = evaluate_mod_p(n, levels, rows, cvec, p, rvals, pre)
        if out is None:
            continue
        Qv, Pv = out
        Qres.append(interp_consecutive(Qv, p))
        Pres.append(interp_consecutive(Pv, p))
        primes.append(p)
        modulus *= p
    Q, _ = crt_signed(Qres, primes)
    P, _ = crt_signed(Pres, primes)
    Q, P = trim(Q), trim(P)
    S = [1] * N
    num = psub(pmul([0] * (N - 1) + [N], Q), pmul(P, S))
    den = pmul([N * c for c in Q], S)
    num_t, den_t = trim(taylor_shift_1(num)), trim(taylor_shift_1(den))
    ok = (num_t[0] == 0 and all(c >= 0 for c in num_t) and any(c > 0 for c in num_t)
          and den_t[0] > 0 and all(c >= 0 for c in den_t))
    log(f"N={N}: T={T}, primes={len(primes)} ({modulus.bit_length()} bits; bound {(H.bit_length()+1)//2 + 1} bits), "
        f"deg num={len(num_t)-1}, certificate {'OK' if ok else 'FAILED'} [{time.time()-t0:.1f}s]")
    return ok, P, Q


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        certify(n)
        sys.stdout.flush()
