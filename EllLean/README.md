# ℓ-graphs are suppressors of selection for the Birth–death Moran process — Lean 4 formalisation

**Main theorem** (`EllFormal/Main.lean`):

```lean
theorem ell_graphs_are_suppressors (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 1 < r) :
    ∃! x : Finset (LV n) → ℝ, (G n).IsFixation r x ∧
      (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2)
```

* `G n` is ℓ_{2n+2}: the clique K_{2n} on `Fin n × Bool` (halves A = `·×false`, B = `·×true`), a hub
  joined to all of A, a hub joined to all of B, and the edge between the two hubs.
* `IsFixation r x` says `x ∅ = 0`, `x univ = 1`, and `x` is harmonic for the Birth–death process with
  mutant fitness `r`. In state S, vertex v changes type at rate `Σ_{u ~ v, u of the other type} f_u / d_u`.
  The per-state normalisation by total fitness does not change harmonic functions. So `x S` is the
  probability that the mutants starting from S take over, and the theorem proves that this function
  exists and is unique.
* `phi0 r N = (1 - r⁻¹)/(1 - r⁻ᴺ)` is the fixation probability on the complete graph K_N.
  `(Σ_v x{v})/N` is the fixation probability of one mutant placed uniformly at random.
* The graph is required to have n ≥ 2. For n = 1 the graph is the 4-cycle, which is regular, so its
  fixation probability equals `phi0` and there is no strict suppression.

## Structure

| module | content |
|---|---|
| `Core` | Bd process on any graph; temperature identity for `r^{-|S|}`; minimum principle; uniqueness; comparison (supersolution) theorem |
| `Ell` | the ℓ-graph; exact lumping of the generator to `(i, j, a, b)` types; reduction to a lumped certificate |
| `Resid` | the chain-scaled residual `resChain` and `lumped_of_resChain` |
| `Poly` | verified nested dense polynomials over ℤ/ℚ; a sound box-positivity test (y/(1+y) substitution, equivalent to Bernstein coefficients) |
| `ResPoly` | residual formulas over polynomials; evaluation lemmas; the scaled form `resUR_chain` |
| `CertN`, `DataN` | per-n checker with its soundness proof (`suppress_of_chkN`); untrusted data reader |
| `N2` … `N29` | certificate data for each n = 2..29, checked by `native_decide` |
| `CertU`, `DataU`, `UnifMain` | uniform checker for all n ≥ 30 (19 families covering r ∈ (1, ∞)); soundness (`unif_sound`) |
| `UData` | the 19 uniform family certificates, checked by `native_decide` |
| `Main` | assembly, plus existence and uniqueness of the fixation probability |

## Trust base

`#print axioms ell_graphs_are_suppressors` lists `propext`, `Classical.choice`, `Quot.sound`, and one
`native_decide` axiom per certificate check (`PC.N2.chk` … `PC.N29.chk`, `PC.UData.chk`). The
certificate checks are run by compiled code (`native_decide`), so they depend on the Lean compiler
being correct in addition to the kernel. Everything else is checked by the kernel. The parsers that read
the data are untrusted: the soundness theorems hold for any parsed data. There is no `sorry`.

## Building

```
lake exe cache get   # Mathlib cache
lake build           # about 10 minutes; the uniform check takes about 80 s, each per-n check takes seconds
```

`tools/` holds the Python scripts that produced the data. You do not need them to check the proof:
`tablecert.py` and `exact_sparse.py` generate the per-n table certificates, and `lean_export*.py` export
the certificates to the token strings embedded in `N*.lean` and `UData.lean`.
