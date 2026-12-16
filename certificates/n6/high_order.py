"""Higher-order large-n ansatz for F (Poisson problem L F = -D r^{-m}) on the l-graph.

F00 = f0 + f1/n + f2/n^2,  F10 = n g0 + g1 + g2/n + g3/n^2,  F11 = n k0 + k1 + k2/n + k3/n^2,
every term = r^{-Z} * polynomial(i, j).  Solved order by order so that the residual
rho = L F + D r^{-m} is O(n^-3) in every hub configuration.
Criterion: R = 2 n^3 (n+1) rho / r^{-Z} is a polynomial in n; rho = O(n^-3) <=> deg_n R <= 1.
"""
import sympy as sp, json, pickle, time

r, i, j, n = sp.symbols("r i j n")


def poly_ansatz(name, deg):
    cs, P = [], 0
    for p in range(deg + 1):
        for q in range(deg + 1 - p):
            c = sp.Symbol(f"{name}_{p}{q}"); cs.append(c); P += c * i**p * j**q
    return P, cs


A = {}   # known pieces, as polynomials (the r^{-Z} factor is implicit)
A["f0"] = -2 * (i + j) / (2 * r - 1)
A["f1"] = sp.sympify("-2*(16*i**2*r**3 - 30*i**2*r**2 + 17*i**2*r - 3*i**2 + 32*i*j*r**3 - 56*i*j*r**2 + 27*i*j*r - 3*i*j - 16*i*r**3 + 18*i*r**2 - 5*i*r + 16*j**2*r**3 - 30*j**2*r**2 + 17*j**2*r - 3*j**2 - 16*j*r**3 + 18*j*r**2 - 5*j*r)/((2*r - 1)**2*(4*r - 3)*(4*r - 1))", locals={"r": r, "i": i, "j": j})
A["g0"] = 2 / (r * (2 * r - 1))
A["g1"] = sp.sympify("-2*(8*i*r**3 - 4*i*r**2 - i*r + 16*j*r**3 - 18*j*r**2 + 5*j*r + 24*r**2 - 24*r + 6)/(r*(2*r - 1)**2*(4*r - 3)*(4*r - 1))", locals={"r": r, "i": i, "j": j})
A["k0"] = 2 * (3 * r - 1) / (r**2 * (2 * r - 1)**2)
for key in ("f2", "g2", "g3", "k1", "k2", "k3"):
    A[key] = 0


def rates(a, b):
    s = 2 * n * (n + 1); S, H = n + 1, 2 * n
    out = [((1, 0, a, b), r * (i * S + j * S + a * H) * (n - i) / s),
           ((0, 1, a, b), r * (i * S + j * S + b * H) * (n - j) / s),
           ((-1, 0, a, b), ((n - i) * S + (n - j) * S + (1 - a) * H) * i / s),
           ((0, -1, a, b), ((n - i) * S + (n - j) * S + (1 - b) * H) * j / s)]
    out.append(((0, 0, 1, b), r * (i * S + b * H) / s) if a == 0 else ((0, 0, 0, b), ((n - i) * S + (1 - b) * H) / s))
    out.append(((0, 0, a, 1), r * (j * S + a * H) / s) if b == 0 else ((0, 0, a, 0), ((n - j) * S + (1 - a) * H) / s))
    return out


def Fpoly(a, b, ii, jj):
    """F / r^{-Z(state)} at state (ii, jj, a, b) as polynomial in n^{±1}."""
    sub = lambda e, x, y: sp.sympify(e).subs({i: x, j: y}, simultaneous=True)
    if (a, b) == (0, 0):
        return sum(sub(A[f"f{k}"], ii, jj) * n**(-k) for k in range(3))
    if (a, b) == (1, 0):
        return sum(sub(A[f"g{k}"], ii, jj) * n**(1 - k) for k in range(4))
    if (a, b) == (0, 1):
        return sum(sub(A[f"g{k}"], jj, ii) * n**(1 - k) for k in range(4))
    return sum(sub(A[f"k{k}"], ii, jj) * n**(1 - k) for k in range(4))


def R_poly(a, b):
    tot = 0
    for (di, dj, na, nb), w in rates(a, b):
        tot += w * (r**(-(di + dj)) * Fpoly(na, nb, i + di, j + dj) - Fpoly(a, b, i, j))
    tot += ((n * a - i) + (n * b - j)) * r**(-(a + b))
    expr = sp.cancel(sp.expand(tot * 2 * n**3 * (n + 1)))
    num, den = sp.fraction(expr)
    assert not den.has(n)
    return sp.Poly(sp.expand(num / den), n), den


def solve_stage(key, config, deg, order_l, extra=None):
    """Make the coefficient of n^order_l in R(config) vanish by choosing A[key]."""
    t0 = time.time()
    P, cs = poly_ansatz(key, deg); A[key] = P
    R, den = R_poly(*config)
    coeff = sp.expand(R.coeff_monomial(n**order_l))
    eqs = sp.Poly(sp.together(coeff).as_numer_denom()[0], i, j).coeffs()
    if extra is not None:
        eqs.append(extra(P))
    sol = list(sp.linsolve(eqs, cs))
    assert len(sol) == 1, f"{key}: {len(sol)} solutions"
    s = dict(zip(cs, sol[0]))
    free = [c for c in cs if s[c].free_symbols & set(cs)]
    s = {c: v.subs({f: 0 for f in cs}) for c, v in s.items()}
    A[key] = sp.factor(P.subs(s))
    print(f"{key}: solved (deg ansatz {deg}, free params set to 0: {len(free)}) [{time.time()-t0:.0f}s]", flush=True)


if __name__ == "__main__":
    # sanity: current residual degrees with known pieces (expect (0,0):<=2, (1,0):<=3, (1,1):<=4)
    # order bookkeeping: R = 2 n^3 (n+1) rho; c_k (coefficient of n^k in rho) <-> R_{k+4}
    solve_stage("k1", (1, 1), 3, 4)            # (1,1): kill c_0  -> R_4
    solve_stage("g2", (1, 0), 4, 3)            # (1,0): kill c_-1 -> R_3
    solve_stage("f2", (0, 0), 5, 2, extra=lambda P: P.subs({i: 0, j: 0}))   # (0,0): kill c_-2 -> R_2
    solve_stage("k2", (1, 1), 5, 3)            # (1,1): kill c_-1
    solve_stage("g3", (1, 0), 6, 2)            # (1,0): kill c_-2
    solve_stage("k3", (1, 1), 7, 2)            # (1,1): kill c_-2
    for cfg in ((0, 0), (1, 0), (1, 1)):
        R, den = R_poly(*cfg)
        print(cfg, "deg_n R =", R.degree(), "(need <= 1)")
    pickle.dump({k: sp.srepr(v) for k, v in A.items()}, open("high_order.pkl", "wb"))
    Q2 = sp.factor(sp.simplify(A["f2"].subs({i: 1, j: 0}) / r + A["g2"].subs({i: 0, j: 0})))
    print("Q2 = f2(1,0) + g2(0,0) =", Q2)
