# ell-graph-suppressors-moran-bd: a Lean proof that every ℓ-graph suppresses selection

**Result.** For every n ≥ 2 and every real r > 1, the ℓ-graph ℓ_{2n+2} (K_{2n} split into halves A, B; hub a
joined to A and to b; hub b joined to B and to a) is a suppressor of selection for the Birth–death Moran process
with uniform initialization: Φ_ℓ(r) < Φ₀(r) = (1 − r⁻¹)/(1 − r⁻ᴺ), N = 2n + 2. The fixation probability exists
and is unique.

This answers part (a) of the Left to Solve biology problem `ell-graph-suppressors-moran-bd`
(repository https://github.com/lefttosolve-bio/left-to-solve-biology; question posed in Alcalde Cuesta, González
Sequeiros and Lozano Rojo, PLoS ONE 2017, which proved only orders 6, 8 and 10).

**Verification status (2026-12-16).** The single-file proof is accepted by the repository's own checker
`tools/guard.py` on Lean v4.33.1 + Mathlib v4.33.1: "kernel accepted; proves Statements/… exactly; axioms within
propext, Classical.choice, Quot.sound" (`submission/guard_verdict_proof.json`). No `sorry`, no `native_decide`.
Official acceptance on Left to Solve requires a maintainer to review and merge the statement (open as PR #1135)
and then CI on the proof PR. A competing all-orders proof by another author is open as PR #97 (see
`handoff/HANDOFF_FOR_SUBMITTING_AGENT.md`).

## Layout

| Path | What |
| --- | --- |
| `submission/Statements/ell-graph-suppressors-moran-bd.lean` | the formal statement (the file in PR #1135) |
| `submission/proofs/ell-graph-suppressors-moran-bd.lean` | the complete proof, one file (477 kB) |
| `submission/guard_verdict_proof.json` | guard.py output of the local full check |
| `MATH.md` | the mathematical proof, step by step, with the Lean names |
| `VERIFY.md` | how to re-check everything |
| `handoff/` | instructions for an agent submitting the PRs, and the state of the repository on 2026-12-16 |
| `lean/EllFormal/` | the proof as separate Lean modules (plus older modules and test files) |
| `lean/assemble.py`, `lean/glue.lean` | build the single submission file from the modules and the certificate data |
| `certificates/` | the whole computational pipeline: LP certificate generators, re-rounding, exporters, independent Python verifiers, all certificate data (`*.pkl`), logs and `PROGRESS.md` |
| `lean/data_old_native_decide/` | data of the first (rejected, `native_decide`) formalisation, kept for history |

The modules used by the submission are: Core, Ell, Resid, Poly, ResPoly, Eng, CertN, CertK, UnifMainK, CertNK,
CertNF, Bridge (plus `glue.lean`). Modules N2–N29, CertU, DataU, UnifMain, UData, Main, CertNK's tree checker and the
K*/E*/D* test files belong to earlier versions or experiments.
