"""Action of the (rate-scaled) generator on functions r^{-m} * phi(i, j, a, b)."""
import sympy as sp

n, i, j, r = sp.symbols("n i j r", positive=True)
S, H = n + 1, 2 * n


def moves(a, b):
    m = []
    m.append(((1, 0, 0, 0), r * (i * S + j * S + a * H) * (n - i)))
    m.append(((0, 1, 0, 0), r * (i * S + j * S + b * H) * (n - j)))
    m.append(((0, 0, 1, 0), r * (1 - a) * (i * S + b * H)))
    m.append(((0, 0, 0, 1), r * (1 - b) * (j * S + a * H)))
    m.append(((-1, 0, 0, 0), ((n - i) * S + (n - j) * S + (1 - a) * H) * i))
    m.append(((0, -1, 0, 0), ((n - i) * S + (n - j) * S + (1 - b) * H) * j))
    m.append(((0, 0, -1, 0), a * ((n - i) * S + (1 - b) * H)))
    m.append(((0, 0, 0, -1), b * ((n - j) * S + (1 - a) * H)))
    return m


def L(phi, a, b):
    """(L f)(i,j,a,b) / r^{-m} for f = r^{-m} phi."""
    tot = 0
    for (di, dj, da, db), w in moves(a, b):
        dm = di + dj + da + db
        tot += w * (r ** (-dm) * phi(i + di, j + dj, a + da, b + db) - phi(i, j, a, b))
    return sp.factor(sp.simplify(tot))


if __name__ == "__main__":
    one = lambda ii, jj, aa, bb: 1
    Da = lambda ii, jj, aa, bb: n * aa - ii
    Db = lambda ii, jj, aa, bb: n * bb - jj
    for a in (0, 1):
        for b in (0, 1):
            print(f"(a,b)=({a},{b})")
            print("   L[r^-m]      / r^-m =", L(one, a, b))
            print("   L[r^-m D_a]  / r^-m =", L(Da, a, b))
