# Every ℓ-graph is a suppressor of selection for the Birth–death Moran process

This note describes the mathematics that the Lean file `submission/proofs/ell-graph-suppressors-moran-bd.lean`
proves. Every step below is checked by the Lean kernel. The only axioms used are `propext`, `Classical.choice` and
`Quot.sound`. The names in `code font` are the Lean declarations in `lean/EllFormal/` (the separate modules that
`lean/assemble.py` concatenates into the single submission file).

## 1. The result

For n ≥ 2 let ℓ_{2n+2} be the graph on A ∪ B ∪ {a, b}, |A| = |B| = n, where A ∪ B induces K_{2n}, a is adjacent to
every vertex of A and to b, and b is adjacent to every vertex of B and to a. Clique vertices have degree 2n, hubs
have degree n + 1. N = 2n + 2.

Birth–death (Bd) updating with mutant fitness r: in state S (the set of mutants) a vertex u reproduces with
probability f_u / F(S) (f_u = r for mutants, 1 for residents, F the total fitness), and its offspring replaces a
neighbour v of u chosen uniformly. Let x(S) be the fixation probability from S, Φ_ℓ(r) = (1/N) Σ_v x({v}) and
Φ₀(r) = (1 − r⁻¹)/(1 − r⁻ᴺ).

**Theorem.** For every n ≥ 2 and every real r > 1, the first-step equations of the fixation probability have a
unique solution x, and Φ_ℓ(r) < Φ₀(r).

Lean: `Bio.ell_graph_suppressors_moran_bd.proof : ∀ n ≥ 2, ∀ r > 1, ∃! x, IsFixationProb r x ∧ Φ_ℓ < Φ₀`
(statement file: `submission/Statements/ell-graph-suppressors-moran-bd.lean`).

## 2. General facts for the Bd process on a finite graph (`Core.lean`)

Time-change the chain so that vertex v flips type at rate
Σ_{u ∉ S, u ~ v} 1/d_u (if v ∈ S) or r · Σ_{u ∈ S, u ~ v} 1/d_u (if v ∉ S). The generator is
(L f)(S) = Σ_v rate(S, v) (f(S △ {v}) − f(S)) (`FGraph.gen`). This time change multiplies all exit rates of a state
by the same positive factor, so it does not change absorption probabilities. `EllBridge.fix_iff` proves that the
statement's discrete first-step equations x(S) = Σ_T P(S, T) x(T) are equivalent to L x = 0 on transient states.

- **Temperature identity** (`gen_mpot`): for the potential m(S) = r^{-|S|},
  (L m)(S) = m(S) (1 − r) Σ_{v ∈ S} (1 − T_v), where T_v = Σ_{u ~ v} 1/d_u is the temperature of v.
- **Maximum principle** (`min_principle`): on a connected graph with r > 0, a function with L f ≤ 0 on transient
  states attains its minimum on {∅, V}. Consequences: uniqueness of the fixation function (`fixation_unique`), and
  with finite-dimensional linear algebra (`LinearMap.injective_iff_surjective`), existence
  (`fixation_exists_unique`).
- **Comparison** (`certificate_bound`, `suppression_of_certificate`): if ψ(∅) = 0, ψ(V) ≥ 0,
  (L ψ)(S) ≤ −m(S) Σ_{v ∈ S} (1 − T_v) on transient S, and Σ_v ψ({v}) < 0, then Φ_G(r) < Φ₀(r).
  Proof idea: f = (r − 1)ψ − m − (1 − m(V)) x + 1 is superharmonic by the temperature identity, vanishes on the
  boundary, so f ≥ 0; summing over singletons gives N(1 − m(V))Φ_G < N(1 − r⁻¹), i.e. Φ_G < Φ₀.

## 3. Reduction to the lumped chain (`Ell.lean`, `Resid.lean`)

ℓ_{2n+2} is invariant under permutations of A and of B, and under the swap (A, a) ↔ (B, b). For ψ that depends only
on (i, j, α, β) = (|S ∩ A|, |S ∩ B|, 1[a ∈ S], 1[b ∈ S]), `gen_lump` computes L ψ exactly as a function of the
lumped state. Write ψ = r^{-(i+j+α+β)} P(i, j, α, β). After multiplying by a common positive factor,
the certificate inequality at state s = (i, j, α, β) becomes

  resChain n r P s ≥ 0

where `resChain` is an explicit finite expression (eight transition terms plus the right-hand side
−(n(α+β) − i − j)). `lumped_of_resChain` proves this equivalence; `suppression_of_lumped_cert` assembles the
comparison theorem. So it suffices to exhibit, for each n ≥ 2 and r > 1, a table P with

  (C1) P(0,0,0,0) = 0,  (C2) P(n,n,1,1) ≥ 0,
  (C3) resChain n r P s ≥ 0 for every transient state s,
  (C4) n (P(1,0,0,0) + P(0,1,0,0)) + P(0,0,1,0) + P(0,0,0,1) < 0.

`CertAt n r` is exactly this. The swap symmetry gives `resChain_swap`: if P(i,j,α,β) = P(j,i,β,α), then only the
"canonical" half of the states needs checking.

At r = 1 an exact solution is P = (n(α + β) − i − j)/(n(n + 3)) (up to the normalisation used in each piece); the
certificates are perturbations of it.

## 4. Certificates

All certificates are piecewise polynomial in the parameters, with exact integer (or rational) coefficients found by
linear programming and then rounded to dyadic grids with equalities re-imposed exactly (`reround.py`,
`reround_inf.py`). The LP solutions are not trusted: Lean re-checks every inequality.

### 4.1 Uniform in n, for n ≥ 12 (`CertK.lean`, `UnifMainK.lean`)

The variables are p₁ (a function of r) and p₂ (in effect 1/n), plus two auxiliary variables u₁, u₂ ∈ [0, 1] that
parametrise the positions i/n, j/n away from the boundary. A family (`FamK`) gives θ-polynomials N_k(p₁, p₂), and
P(i, j, α, β) is a quadratic form `quadPH` in (i/n, j/n) with coefficients θ_k = N_k / D_n. The residual becomes a
polynomial in (p₁, p₂, u₁, u₂) on a box, and (C3) becomes its positivity on that box. Coverage of r > 1:

- window: r ∈ (1, 1 + 3/n] (variables σ = n(r − 1) and 1/n),
- mid: r ∈ [1 + 3/n, 1.05],
- bulk: 20 pieces covering [1.05, 12] (a chain of intervals whose union is checked by `chainU`),
- large r: r ≥ 12 (variable 1/r).

Lattice points near the corners (i or j < 4) are checked separately as exact points; the rest uses the u-variables
(`chkInner`, `chkOuter`). `unif_sound` proves: if `chkAllU 12 W M Bs I = true`, then `CertAt n r` for every n ≥ 12
and r > 1.

### 4.2 Per n, for n = 2, …, 11 (`CertNF.lean`)

For each n, the range r > 1 is split into pieces (an anchored piece near r = 1, several mid pieces, and an r → ∞
piece in 1/r). On each piece every state's value P_s is a polynomial of degree ≤ 3 in one variable v, and each
residual R_s(v) is a polynomial of degree ≤ 4 in v. `suppress_of_chkNF` proves that `chkNF n ps = true` implies the
theorem for that n.

### 4.3 The positivity engine (`Eng.lean`)

Positivity of a polynomial on a box [a₁/q₁, b₁/q₁] × … is reduced to nonnegativity of coefficients: substitute
v_i = (a_i + b_i y_i)/(q_i(1 + y_i)) and clear the positive denominators; the result H(y) is a polynomial in
y ≥ 0, and nonnegative coefficients imply H ≥ 0 (this is the Bernstein test in another basis). The coefficients are
never expanded symbolically. Instead H is evaluated at y_i = B^{S_i} for a large power of two B (Kronecker
substitution), which packs all coefficients into one integer. A majorant pass bounds every coefficient by B/2, so
the base-B digits of that integer are exactly the coefficients, and `smallDigits` checks them.

`kcheck_sound`: if `kcheck bx e = true`, then 0 ≤ e(x) for every x in the box. The proof goes through nested
lists of coefficients (`NL`), domination (`Dom`), shapes (`Shape`), digit uniqueness (`kron_nonneg`) and an
endpoint argument for half-open boxes (`nonneg_at_zero`).

### 4.4 Kernel checking

Each certificate check is a Boolean computation proved `= true` by `decide +kernel`: the Lean kernel evaluates it
(with GMP-accelerated natural-number arithmetic). There is no `native_decide`, so the compiler is not trusted.

## 5. Assembly (`glue.lean`)

- n ≤ 11: `interval_cases n`, then `suppress_of_chkNF n P_n c_n`.
- n ≥ 12: `unif_sound 12 … uall`, then `suppress_of_certAt`.
- Existence and uniqueness: `fixation_exists_unique`.
- Bridge to the statement's definitions: `EllBridge.fix_iff`.

## 6. History of the computation (`certificates/PROGRESS.md`)

Before the Lean proof, the result was established by separate exact computations in Python, all kept in
`certificates/`: determinant certificates for N ≤ 34; per-n LP certificates for n = 17..61 (`fullr2.py`,
independently re-verified by `verify_cert.py`); uniform certificates for n ≥ 30 (`unif2.py`, `unif_win.py`,
`unif_mid.py`, `unif_inf.py`, independently re-verified by `verify_uniform.py` with sympy). The Lean proof uses
newly generated, smaller certificates: uniform families valid from n ≥ 12, and per-n tables for n ≤ 11
(`tablecert.py` → `lean_export_nk.py`/`export_h.py` → `compact_ph.py`).
