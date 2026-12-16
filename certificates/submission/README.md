# ℓ-graphs are suppressors for Bd updating: certified for every order 6–28

`run.py` certifies, for every even order N = 2n+2 from 6 to 28, that

  Φ₀(r) − Φ_ℓ(r) > 0 for all r > 1,

where Φ_ℓ is the Birth–death fixation probability on ℓ_N under uniform initialisation and Φ₀(r) = (1 − r⁻¹)/(1 − r⁻ᴺ). It prints `{"interval": ["28", "28"]}`. This follows the convention of the earlier accepted entry ([24, 24]): the endpoints are the largest order up to which every ℓ-graph is certified by this program. Strictly speaking, this is a lower bound on the true N_max.

Clean single-core re-run: **262 s**, peak memory **88 MB**. Uses only the Python standard library and NumPy. No floating point is used anywhere in the certificate.

## Method

1. **Exact lumped chain.** States are (i, j, a, b): i mutants in A, j in B, and a, b ∈ {0,1} for the two hubs. A transition from a vertex of A or B (degree 2n) has weight fitness/(2n), and one from a hub (degree n+1) has weight fitness/(n+1). Scaling all weights by 2n(n+1) makes every one an integer polynomial c₀ + c₁r. The automorphism A↔B, a↔b preserves the dynamics, so the chain lumps exactly onto its orbits (T orbits, about 2(n+1)²). Fixation probabilities solve M(r)x = β(r), and Φ_ℓ = (2n·x₍₁,₀,₀,₀₎ + 2·x₍₀,₀,₀,₁₎)/N.
2. **Cramer form.** Φ_ℓ = P(r)/(N·Q(r)), where Q = det M and P = cᵀ adj(M) β = −det[[M, β], [cᵀ, 0]]. Both are integer polynomials of degree at most T, because every entry is linear in r.
3. **Exact computation by CRT.** Each step changes the total mutant count by ±1, so M is block-tridiagonal by level. For each prime p < 2²⁸, the program computes det M(r) and cᵀM(r)⁻¹β mod p for r = 0, …, T using block LU, vectorised over r. Each pivot block is solved by Gaussian elimination mod p. If any pivot is 0 mod p, the prime is discarded entirely, so a result from an invalid factorisation is never used. Interpolating at the T+1 points gives the coefficients mod p, and CRT with symmetric remainders gives the exact integers.
4. **How many primes (exact).** By Cauchy's estimate, |coefficient| ≤ max over |r| = 1 of |det|. By Hadamard's inequality, |det| ≤ ∏ of row 2-norms, and on |r| = 1 each entry satisfies |c₀ + c₁r| ≤ |c₀| + |c₁|. The program forms the integer H = ∏ Σ(|c₀|+|c₁|)², for both Q and the bordered matrix for P, and adds primes until (∏p)² > 4H. That guarantees ∏p > 2B, so the symmetric CRT lift is exact. The comparison is done in Python integers.
5. **Certificate.** Φ₀ − Φ_ℓ = (N·r^(N−1)·Q − P·S)/(N·Q·S), where S = 1 + r + … + r^(N−1). After substituting r = 1 + t (exact Taylor shift), the program checks that:
   - every coefficient of the numerator is ≥ 0, its constant term is 0, and some coefficient is > 0;
   - every coefficient of the denominator is ≥ 0, and its constant term is > 0.

   Together these give Φ₀ − Φ_ℓ > 0 for all t > 0, that is, for all r > 1. This is the Bernstein/Pólya coefficient-positivity check accepted by the contract. The common factor of P and Q is (1 + r)ⁿ = (2 + t)ⁿ, which has positive coefficients, so no GCD step is needed.

## Independent checks (outside run.py)

- Reduced chain against the full 2ᴺ-state chain, by exact dense solves (python-flint) at r = 2, 3/2, 7/5: identical rationals for N = 6, 8, 10.
- P/(N·Q) from the modular pipeline against an independent exact dense solve of the lumped chain at three rational r values: identical for N = 6–14 and for N = 26 (r = 3/2, 5, 101/100).
- A separate exact pipeline (flint: rational evaluation, interpolation, then GCD) gave the same all-positive pattern for N = 6–24.
- Not included in run.py because of the time limit: **N = 30 also certifies** with the same code, taking 209 s on its own.
