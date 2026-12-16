"""Next-order large-n expansion of Q = E_unif ∫ D r^{-m} dt for the l-graph (fixed r > 1).

Real-time rates (scaled weights / 2n(n+1)).  F solves  L F = -D r^{-m},  F = 0 at extinction.
Ansatz (Z = i + j, E = r^{-Z}):
   no hub     F00(i,j) = f0 + f1/n          f0 = E*P0,   f1 = E*P1(i,j)
   hub a only F10(i,j) = n g0 + g1          g0 = E*G0,   g1 = E*G1(i,j)
   hub b only F01(i,j) = F10(j,i)           (symmetry)
   both hubs  F11(i,j) = n k0 + k1          k0 = E*K0(i,j)
Exact rates are expanded in eps = 1/n by sympy.  Then
   N^2 (Phi0 - Phi_l) -> -2 (r-1) Q1,   Q1 = f1(1,0) + g1(0,0).
"""
import sympy as sp

r, i, j = sp.symbols("r i j")
n = sp.Symbol("nn")
eps = 1 / n


def rates(a, b):
    """List of ((di, dj, na, nb), real rate) for state (i, j, a, b)."""
    s = 2 * n * (n + 1)
    S, H = n + 1, 2 * n
    out = [((1, 0, a, b), r * (i * S + j * S + a * H) * (n - i) / s),
           ((0, 1, a, b), r * (i * S + j * S + b * H) * (n - j) / s),
           ((-1, 0, a, b), ((n - i) * S + (n - j) * S + (1 - a) * H) * i / s),
           ((0, -1, a, b), ((n - i) * S + (n - j) * S + (1 - b) * H) * j / s)]
    if a == 0:
        out.append(((0, 0, 1, b), r * (i * S + b * H) / s))
    else:
        out.append(((0, 0, 0, b), ((n - i) * S + (1 - b) * H) / s))
    if b == 0:
        out.append(((0, 0, a, 1), r * (j * S + a * H) / s))
    else:
        out.append(((0, 0, a, 0), ((n - j) * S + (1 - a) * H) / s))
    return out


def poly_ansatz(name, deg):
    cs, P = [], 0
    for p in range(deg + 1):
        for q in range(deg + 1 - p):
            c = sp.Symbol(f"{name}_{p}{q}")
            cs.append(c)
            P += c * i ** p * j ** q
    return P, cs


DEG = 4
alpha = 2 / (r * (2 * r - 1))
P0 = -2 * (i + j) / (2 * r - 1)          # f0 = -2 Z r^{-Z} / (2r-1)
G0 = alpha                                # g0 = alpha r^{-Z}
K0sym, K0cs = poly_ansatz("k", 0)         # k0 = beta r^{-Z} (solved for)
P1, P1cs = poly_ansatz("p", DEG)
G1, G1cs = poly_ansatz("g", DEG)


def F(a, b, ii, jj):
    """F at state (ii, jj, a, b) divided by r^{-(i+j)} (so shifts carry r^{-(dZ)})."""
    rel = r ** (-((ii + jj) - (i + j)))
    sw = {i: jj, j: ii}
    if (a, b) == (0, 0):
        return rel * (P0 + eps * P1).subs({i: ii, j: jj}, simultaneous=True)
    if (a, b) == (1, 0):
        return rel * (n * G0 + G1).subs({i: ii, j: jj}, simultaneous=True)
    if (a, b) == (0, 1):
        return rel * (n * G0 + G1).subs({i: jj, j: ii}, simultaneous=True)
    return rel * (n * K0sym)


def residual_poly(a, b):
    """R = 2 n^2 (n+1) * (L F + D r^{-m}) / r^{-Z}, an exact polynomial in n (n kept symbolic)."""
    tot = 0
    for (di, dj, na, nb), w in rates(a, b):
        tot += w * (F(na, nb, i + di, j + dj) - F(a, b, i, j))
    D = (n * a - i) + (n * b - j)
    tot += D * r ** (-(a + b))
    expr = sp.cancel(sp.expand(tot * 2 * n**2 * (n + 1)))
    num, den = sp.fraction(expr)
    assert not den.has(n), den
    return sp.Poly(sp.expand(num / den), n)

def coeffs_ij(e):
    return sp.Poly(sp.expand(e), i, j).coeffs()

eqs = []
R11 = residual_poly(1, 1); c = dict(zip([m[0] for m in R11.monoms()], R11.coeffs()))
eqs += coeffs_ij(c.get(4, 0) / 2)                       # order n of F11 equation
R10 = residual_poly(1, 0); c = dict(zip([m[0] for m in R10.monoms()], R10.coeffs()))
print("R10 degree", R10.degree())
chk_g0 = sp.simplify(c.get(4, 0) / 2)                   # order n  (g0 equation)
eqs += coeffs_ij((c.get(3, 0) - c.get(4, 0)) / 2)       # order 1  (g1 equation)
R00 = residual_poly(0, 0); c = dict(zip([m[0] for m in R00.monoms()], R00.coeffs()))
print("R00 degree", R00.degree())
chk_f0 = sp.simplify(c.get(3, 0) / 2)                   # order 1  (f0 equation)
eqs += coeffs_ij((c.get(2, 0) - c.get(3, 0)) / 2)       # order 1/n (f1 equation)
eqs.append(P1.subs({i: 0, j: 0}))

print("check g0 equation residual:", chk_g0)
print("check f0 equation residual:", chk_f0)
unknowns = K0cs + P1cs + G1cs
sol = [dict(zip(unknowns, t)) for t in sp.linsolve(eqs, unknowns)]
print("solutions found:", len(sol))
if sol:
    s = sol[0]
    free = [u for u in unknowns if u not in s]
    print("free parameters:", free)
    beta = sp.factor(K0sym.subs(s))
    print("k0 = beta r^{-Z}, beta =", beta)
    g1 = sp.factor(G1.subs(s)); f1 = sp.factor(P1.subs(s))
    print("g1 / r^{-Z} =", g1)
    print("f1 / r^{-Z} =", f1)
    Q1 = sp.factor(sp.simplify(f1.subs({i: 1, j: 0}) / r + g1.subs({i: 0, j: 0})))
    print("Q1 = f1(1,0) + g1(0,0) =", Q1)
    glim = sp.factor(sp.simplify(-2 * (r - 1) * Q1))
    print("predicted g(r) = -2(r-1) Q1 =", glim)
    print("matches 12(r-1)/(r(4r-1)(4r-3)):",
          sp.simplify(glim - 12 * (r - 1) / (r * (4 * r - 1) * (4 * r - 3))) == 0)
