# Re-checking the proof

## The official way (what Left to Solve runs)

```bash
git clone https://github.com/lefttosolve-bio/left-to-solve-biology.git
cd left-to-solve-biology
cp <this repo>/submission/Statements/ell-graph-suppressors-moran-bd.lean Statements/
cp <this repo>/submission/proofs/ell-graph-suppressors-moran-bd.lean proofs/
lake exe cache get                                   # Mathlib v4.33.1 build cache
lake build 'Statements.«ell-graph-suppressors-moran-bd»'
python3 -I tools/guard.py Statements/ell-graph-suppressors-moran-bd.lean
python3 -I tools/guard.py --timeout 1200 proofs/ell-graph-suppressors-moran-bd.lean
```

Expected: `accepted`, axioms `[propext, Classical.choice, Quot.sound]`. Local reference run: 806 s on a 2-core
2.1 GHz Xeon, peak memory about 2.8 GB.

Without the biology repository, with any Lean v4.33.1 + Mathlib v4.33.1 project: put the statement file at
`Statements/ell-graph-suppressors-moran-bd.lean` in a library named `Statements`, build it, then run
`lake env lean proofs/ell-graph-suppressors-moran-bd.lean` and add `#print axioms Bio.ell_graph_suppressors_moran_bd.proof`.

## Rebuilding the single file from the modules

`lean/assemble.py` concatenates the modules in `lean/EllFormal/` (inlining section variables, which guard.py
forbids, and dropping unused declarations), adds the certificate data and `lean/glue.lean`:

```bash
python3 lean/assemble.py OUT.lean certificates/famk12r2.pkl certificates/pc_
```

The paths inside `assemble.py` point to the original workspace (`/home/claude/ell/...`); change `D` at its top to
`lean/EllFormal/` when running it elsewhere.

## Regenerating the certificate data

- Per-n tables (n = 2..11): `certificates/tablecert.py` (LP, writes `tcert_n{n}.pkl`) → `certificates/export_h.py n`
  (rounding, Lean terms, `ph_{n}.pkl`) → `certificates/compact_ph.py` (`pc_{n}.pkl`, the format in the proof).
- Uniform families (n ≥ 12): `certificates/n12/` (window `unif_win2_53.py`, mid `unif_mid.py`, bulk `unif2.py` via
  `sweep_big.py`/sweep scripts, large r `unif_inf.py`) → `certificates/reround2.py` (14–16-bit grids, files in
  `certificates/n12r2/rr_*.pkl`) → `certificates/lean_export_k.py n12r2x famk12r2.pkl 12`.
- Independent Python checks of the earlier certificates: `verify_cert.py`, `verify_uniform.py` (see `PROGRESS.md`).

None of these programs is trusted by the proof: the Lean kernel re-checks every certificate.
