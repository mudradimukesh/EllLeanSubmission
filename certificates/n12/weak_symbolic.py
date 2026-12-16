"""Symbolic proof (for all n) of the first-order behaviour of Phi_l at r = 1.

x(r) = x0 + t*x1 + O(t^2), r = 1 + t.  We posit x1 as a general quadratic in
(i, j) for each hub configuration (a, b), substitute into the order-t equations
of the Bd chain as polynomial identities in i, j, n, impose the boundary
conditions, and solve.  A polynomial solution satisfying every transient-state
equation and both boundary conditions IS the unique solution."""
import sympy as sp

n, i, j = sp.symbols("n i j")
S, H = n + 1, 2 * n            # weights scaled by 2n(n+1)


def moves(a, b):
    """List of (target-shift, w0, w1): weight at r = 1+t is w0 + t*w1.
    Shifts are (di, dj, new_a, new_b)."""
    mut = []   # mutant reproduction: weight r = 1 + t  -> (w, w)
    res = []   # resident reproduction: weight 1        -> (w, 0)
    mut.append(((1, 0, a, b), (i * S + j * S + a * H) * (n - i)))
    mut.append(((0, 1, a, b), (i * S + j * S + b * H) * (n - j)))
    mut.append(((0, 0, 1, b), (1 - a) * (i * S + b * H)))
    mut.append(((0, 0, a, 1), (1 - b) * (j * S + a * H)))
    res.append(((-1, 0, a, b), ((n - i) * S + (n - j) * S + (1 - a) * H) * i))
    res.append(((0, -1, a, b), ((n - i) * S + (n - j) * S + (1 - b) * H) * j))
    res.append(((0, 0, 0, b), a * ((n - i) * S + (1 - b) * H)))
    res.append(((0, 0, a, 0), b * ((n - j) * S + (1 - a) * H)))
    return [(sh, w, w) for sh, w in mut] + [(sh, w, 0) for sh, w in res]


Z = (n + 3) / (n + 1)
pc, ph = 1 / (2 * n) / Z, 1 / (n + 1) / Z


def x0(ii, jj, a, b):
    return (ii + jj) * pc + (a + b) * ph


coef = {}
mons = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
for a in (0, 1):
    for b in (0, 1):
        for p, q in mons:
            coef[(a, b, p, q)] = sp.Symbol(f"c_{a}{b}_{p}{q}")


def x1(ii, jj, a, b):
    return sum(coef[(a, b, p, q)] * ii ** p * jj ** q for p, q in mons)


eqs = []
# zeroth order sanity: x0 must be harmonic for the neutral chain
for a in (0, 1):
    for b in (0, 1):
        z = sum(w0 * (x0(i + di, j + dj, na, nb) - x0(i, j, a, b))
                for (di, dj, na, nb), w0, w1 in moves(a, b))
        assert sp.simplify(z) == 0, "x0 not harmonic"
        e = sum(w0 * (x1(i + di, j + dj, na, nb) - x1(i, j, a, b))
                + w1 * (x0(i + di, j + dj, na, nb) - x0(i, j, a, b))
                for (di, dj, na, nb), w0, w1 in moves(a, b))
        e = sp.Poly(sp.expand(sp.together(e) * n * (n + 3)), i, j)
        eqs += e.coeffs()
# boundary conditions: x(empty) = 0, x(full) = 1 hold exactly for x0; x1 vanishes there
eqs.append(x1(0, 0, 0, 0))
eqs.append(x1(n, n, 1, 1))
sol = sp.solve(eqs, list(coef.values()), dict=True)
assert len(sol) == 1, f"solutions: {len(sol)}"
sol = sol[0]
free = [c for c in coef.values() if c not in sol]
print("unknowns:", len(coef), " free after solve:", free)
X1 = lambda *s: sp.simplify(x1(*s).subs(sol))
N = 2 * n + 2
phi1 = sp.factor(sp.simplify((n * X1(1, 0, 0, 0) + n * X1(0, 1, 0, 0)
                               + X1(0, 0, 1, 0) + X1(0, 0, 0, 1)) / N))
gap = sp.factor(sp.simplify((N - 1) / (2 * N) - phi1))
print("Phi_l'(1) =", phi1)
print("Phi_0'(1) - Phi_l'(1) =", gap)
conj = 3 * (n - 1) ** 2 / (2 * (n + 1) * (3 * n ** 3 + 22 * n ** 2 + 51 * n + 20))
print("matches fitted closed form:", sp.simplify(gap - conj) == 0)

# ---- explicit form of x1, compared with the "Moran in W" quadratic -----------
W = lambda ii, jj, a, b: (ii + jj) + (a + b) * 2 * n / (n + 1)      # weights ∝ 1/degree
Wt = W(n, n, 1, 1)
moran_q = lambda ii, jj, a, b: W(ii, jj, a, b) * (Wt - W(ii, jj, a, b)) / (2 * Wt)
for a in (0, 1):
    for b in (0, 1):
        d = sp.factor(sp.simplify(X1(i, j, a, b) - moran_q(i, j, a, b)))
        print(f"(a,b)=({a},{b}):  x1 - W(Wt-W)/(2Wt) =", d)
