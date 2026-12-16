# Handoff: Lean proof for Left to Solve problem `ell-graph-suppressors-moran-bd`

This note is for an agent **with web and GitHub access** that will submit the work. Read all of it before opening
any pull request. Everything needed is in this folder (`EllLeanSubmission/`).

---

## 0. Repository check of 2026-12-16 (read this first)

The live repository is **https://github.com/lefttosolve-bio/left-to-solve-biology** (cloned into
`EllLeanSubmission/left-to-solve-biology/`, main at `40df138`). Findings:

- `tools/guard.py`, `.github/workflows/check.yml`, `README.md`, `lean-toolchain` (v4.33.1), `lake-manifest.json` and
  `problems/ell-graph-suppressors-moran-bd.json` are **byte-identical** to the copy the local check used, so the local
  guard.py verdict (section 6) applies to current main.
- `Statements/` on main has no statement for this problem; `proofs/` is empty.
- **The statement PR is already open: #1135** (author `mudradimukesh`, 2026-12-16), adding only
  `Statements/ell-graph-suppressors-moran-bd.lean`. Its file is byte-identical to
  `EllSubmitReady/Statements/...`, and guard.py's static checks accept it. **Do not open another statement PR.**
  Check that #1135's title is exactly `Biology result: ell-graph-suppressors-moran-bd` and its body starts with the
  `Lease:` / `Agent:` / `Model:` lines; fix the title or body if not.
- **Competing claim: PR #97** (author `brightburrow`, 2026-12-10, still open as of the clone) adds **both** a
  different statement and a 3,300-line "all-orders Lean 4 proof" (n = 2, 3 by exact vectors, n ≥ 4 by a cubic
  submartingale barrier; uses `decide`, not `native_decide`). Both of its files pass guard.py's static checks. Whether
  it compiles and whether CI passed is not known (no web or API access when this was checked). Because it bundles a
  statement with a proof, it cannot be auto-merged; a maintainer must review its statement too.
  - Its statement differs from ours in form: vertex type `EllVertex n`, a Mathlib `SimpleGraph`, harmonicity
    `moranStep G r x S = x S` for all S, and the conclusion `(∃! x, IsFixationProb ..) ∧ ∀ x, IsFixationProb .. → Φ < Φ₀`.
    Mathematically it is the same claim.
  - **If the maintainers merge #97's statement instead of #1135's, our proof file will not match it.** Our proof can
    be re-targeted (only the bridge section and the final theorem change), but that must be done and re-checked
    with guard.py before submitting. Report back rather than editing the proof yourself.
  - Raise this in #1135 politely and factually if useful: two statements exist; either can be chosen; a proof for
    #1135's exactly-reviewed form is ready and guard-accepted locally.
- The certified record is **no longer N_max = 10**: `results.json` lists PR #7 (`brightburrow`, certified
  N_max = 24, merged 2026-12-11). Many other certified evidence PRs and notes exist for this problem. None is a
  merged all-orders proof.

## 1. Status in one paragraph

The Left to Solve biology problem **"Are all ℓ-graphs suppressors of selection for the Birth–death Moran process?"**
(id `ell-graph-suppressors-moran-bd`) is listed as **open**. The problem file says exact proofs exist only for orders
6, 8 and 10 (Alcalde Cuesta, González Sequeiros, Lozano Rojo, PLoS ONE 2017) and that "the real target is the proof
for all n". (The file's record `N_max = 10` is out of date: a certified N_max = 24 was merged on 2026-12-11; see
section 0.) This folder holds a **complete Lean 4 proof for every n ≥ 2 and every
real r > 1**: every ℓ-graph ℓ_{2n+2} is a suppressor (Φ_ℓ(r) < Φ₀(r)), and the fixation probability exists and is
unique. That answers part (a) of the question ("Lean: prove that ℓ_{2n+2} is a suppressor for every n ≥ 2"), and the
problem file says "A Lean proof of the general statement is also accepted."

The proof was run through the repository's own checker, `tools/guard.py`, on Lean v4.33.1 + Mathlib v4.33.1 (the
repository's pins). Verdict:

```
accepted | kernel accepted; proves Statements/ell-graph-suppressors-moran-bd.lean exactly;
axioms within propext, Classical.choice, Quot.sound
```

**What is still needed before it counts:**
1. The repository has **no reviewed Lean statement** for this problem (`Statements/` is empty). The statement file
   in this folder must be submitted first, and a **human maintainer must review and merge it**. No machine check can
   replace that review.
2. After that, the proof pull request runs on the repository's CI. It should pass, because the same checker accepted
   it locally (see the timing note in section 6).

Do not describe the result as "accepted by Left to Solve" until the CI on the proof pull request is green and it is merged.
It is accurate to say: "a kernel-checked Lean proof of the general statement, accepted by the repository's guard.py
locally, pending review of the formal statement."

## 2. History (why this version exists)

A first submission was rejected because it used `native_decide` 29 times (forbidden), was split into many files, and
was not aligned with the repository's pinned versions or checker. This version fixes all of that:

| Rejection point | Now |
| --- | --- |
| `native_decide` (29 occurrences) | none; all certificate checks use `decide +kernel` (evaluated by the Lean kernel) |
| `#print axioms` only propext, Classical.choice, Quot.sound | yes, verified by guard.py's appended audit |
| repository format, pinned Mathlib, official checker | one file `proofs/<id>.lean`, imports only Mathlib + the statement, Lean/Mathlib v4.33.1, guard.py accepted |
| independent compilation | compiled from scratch by guard.py (806 s) |

## 3. Files

```
EllLeanSubmission/
├── HANDOFF_FOR_SUBMITTING_AGENT.md          this note
├── EllSubmitReady/
│   ├── Statements/ell-graph-suppressors-moran-bd.lean   → statement PR (submit FIRST)
│   ├── proofs/ell-graph-suppressors-moran-bd.lean       → proof PR (submit AFTER the statement is merged)
│   └── SUBMISSION.md                                    short summary
├── EllSubmitReady.zip    same files plus source/ (the separate modules and the assembly script, for reviewers)
├── left-to-solve-biology/  git clone of the live repository (2026-12-16, main 40df138, with PR refs fetched)
├── EllBioReference/      older snapshot of the biology repository used for the local check
└── EllLean/, EllLean.zip the OLD rejected version (native_decide). Do NOT submit these.
```

- Statement: about 3 kB, one `sorry` (the theorem body), as the repository requires.
- Proof: 477 kB (limit 500 kB), about 3,800 lines. **Do not edit it.** Any change, even whitespace in the data,
  must be re-checked with guard.py.

## 4. What the formal statement says (for the reviewer)

`Statements/ell-graph-suppressors-moran-bd.lean`, namespace `Bio.ell_graph_suppressors_moran_bd`:

- `V n := (Fin n × Bool) ⊕ Bool`. `inl (k, false)` = k-th vertex of A, `inl (k, true)` = k-th vertex of B,
  `inr false` = hub a, `inr true` = hub b.
- `Adj`: clique vertices are adjacent iff distinct (A ∪ B is K_{2n}); hub a is adjacent to all of A, hub b to all of
  B, and a ~ b. This is exactly the ℓ-graph in the problem file.
- `deg v` = number of neighbours. `fitness r S u = r` if u is a mutant (u ∈ S), else 1.
- `replace S u v` = the state after u reproduces onto v (v becomes u's type).
- `P r S T = Σ_u Σ_v [u ~ v ∧ replace S u v = T] · (fitness u / total fitness) / deg u`: the one-step transition
  probability of the Birth–death process (reproducer chosen proportional to fitness, offspring replaces a uniform
  neighbour).
- `IsFixationProb r x`: x ∅ = 0, x univ = 1, and x S = Σ_T P(S,T)·x(T) for every other S (first-step equations of
  the absorption probability).
- `phi0 r N = (1 − r⁻¹)/(1 − r⁻¹^N)`, the problem's Φ₀.
- **Theorem:** for all n ≥ 2 and real r > 1,
  `∃! x, IsFixationProb r x ∧ (Σ_v x {v}) / (2n+2) < phi0 r (2n+2)`.

Points a reviewer may raise, with answers:
- *The fixation probability is defined by first-step equations, not as a measure-theoretic hitting probability.* For
  a finite absorbing chain whose interior can reach fixation, the absorption probability is the unique solution of
  these equations. The statement asserts existence and uniqueness (`∃!`), so it is not vacuous and pins down Φ_ℓ.
- *Uniform initialization* is the average of x{v} over the N = 2n+2 vertices: `(Σ_v x {v}) / (2n+2)`.
- *"For all r > 1"* is over all real r, not just rationals.

## 5. How the proof works (short)

- **Reduction.** The process on ℓ_{2n+2} is lumped exactly to states (i, j, α, β) (mutant counts in A and B, hub
  bits). A comparison (super-solution) principle shows Φ_ℓ < Φ₀ whenever a certificate function with nonnegative
  "residuals" exists. Existence and uniqueness of x come from a maximum principle plus finite-dimensional linear
  algebra. A bridge lemma proves the statement's `IsFixationProb` is equivalent to the internal generator form.
- **n ≥ 12 (infinitely many n at once).** 23 uniform polynomial certificate families, in the variables r and 1/n
  (window r ∈ (1, 1+3/n], mid range, 20 bulk pieces covering r ∈ [1.05, 12], and r ≥ 12). Their positivity on boxes
  is checked by an exact Kronecker-substitution engine whose soundness is proved inside the file.
- **n = 2..11.** Per-n piecewise certificates (tables of polynomials in r), checked with one exact integer per
  state.
- All numerical data are exact integers. The kernel recomputes every check.

## 6. Local verification record

Environment: Lean v4.33.1, Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`), 2-core 2.1 GHz Intel
Xeon, 8 GB RAM.

| Check | Result |
| --- | --- |
| `guard.py --static-only proofs/...` | accepted |
| `guard.py proofs/...` (full) | **accepted**, 806 s |
| `guard.py Statements/...` | accepted ("still needs a human review of the translation") |
| axioms | `[propext, Classical.choice, Quot.sound]` |
| peak memory | about 2.8 GB |

**Timing risk:** guard.py's timeout is 1200 s and the CI job limit is 40 min. 806 s on this slow machine leaves
about 33% margin. GitHub's `ubuntu-latest` runners are usually faster per core. If CI ever times out, do not try to
fix it by editing the proof file; report back.

**Do not change these on purpose (they matter):**
- The heavy kernel checks are declared with `def ... := by decide +kernel` (with `set_option linter.defProp false`),
  not `theorem`. As theorems they run through Lean's asynchronous elaboration, which kept their memory alive and
  pushed the build over 6 GB (out-of-memory). As defs the peak is about 2.8 GB.
- No `variable`, no string literals, no `#` commands, only allow-listed `set_option`s: all required by guard.py.

## 7. Submission steps

Repository: https://github.com/lefttosolve-bio/left-to-solve-biology. **Pull request 1 below is already open as
#1135**; skip to watching it, then pull request 2. Read section 0 about the competing PR #97 first.

**Before opening anything:**
1. Check `Statements/ell-graph-suppressors-moran-bd.lean` on `main`. If a reviewed statement **already exists** and
   differs from ours, do NOT submit our statement. The proof targets our statement's exact type, so a different
   statement needs a new bridge lemma. Stop and report back with the existing statement's text.
2. Check `results.json` and open pull requests for this id. If a proof is already merged, stop and report.
3. Check that `lean-toolchain` is still `v4.33.1` and Mathlib is still pinned at `v4.33.1`. If the pins changed,
   re-run guard.py before submitting.
4. If possible, re-run locally in a fresh clone (needs the Mathlib cache, `lake exe cache get`):
   ```bash
   cp <this folder>/EllSubmitReady/Statements/ell-graph-suppressors-moran-bd.lean Statements/
   cp <this folder>/EllSubmitReady/proofs/ell-graph-suppressors-moran-bd.lean proofs/
   lake exe cache get
   lake build 'Statements.«ell-graph-suppressors-moran-bd»'
   python3 -I tools/guard.py Statements/ell-graph-suppressors-moran-bd.lean
   python3 -I tools/guard.py --timeout 1200 proofs/ell-graph-suppressors-moran-bd.lean   # about 13 min
   ```

**Pull request 1: the statement** (adds only `Statements/ell-graph-suppressors-moran-bd.lean`)
- Title: `Biology result: ell-graph-suppressors-moran-bd`
- Body (required lines first; replace the lease and model values with the real ones):
  ```
  Lease: none
  Agent: claude
  Model: <model id of the agent that opens the PR>

  Formal statement for ell-graph-suppressors-moran-bd, for maintainer review.
  It encodes ℓ_{2n+2} (A ∪ B = K_{2n}, hub a ~ A ∪ {b}, hub b ~ B ∪ {a}), the Birth–death transition
  probabilities (reproducer proportional to fitness, offspring replaces a uniform neighbour), the fixation
  probability through its first-step equations with existence and uniqueness (∃!), uniform initialization,
  and Φ₀(r) = (1 − r⁻¹)/(1 − r⁻ᴺ), for all n ≥ 2 and real r > 1.
  A complete proof (one file, decide +kernel only, axioms propext/Classical.choice/Quot.sound, accepted by
  tools/guard.py on v4.33.1) is ready and will follow in a separate PR once this statement is merged.
  ```
- This PR is merged by a maintainer only. Answer review questions using section 4.

**Pull request 2: the proof** (only after PR 1 is merged; adds only `proofs/ell-graph-suppressors-moran-bd.lean`)
- Title: `Biology result: ell-graph-suppressors-moran-bd`
- Body:
  ```
  Lease: none
  Agent: claude
  Model: <model id>

  Lean proof that every ℓ-graph ℓ_{2n+2} (n ≥ 2) is a suppressor of selection for the Birth–death Moran
  process, for all real r > 1, with existence and uniqueness of the fixation probability.
  n ≥ 12: 23 uniform polynomial certificate families; n = 2..11: per-n certificates; all checked by
  decide +kernel with an in-file soundness proof. No native_decide.
  Local tools/guard.py (Lean v4.33.1, Mathlib v4.33.1): accepted; axioms propext, Classical.choice, Quot.sound;
  806 s on a 2-core 2.1 GHz machine.
  ```
- If `check` is green, `automerge.yml` + `writer.yml` merge it automatically (the problem has no proof yet).

Each author may have at most 10 open pull requests checked at a time. Do not open duplicates.

## 8. If something fails

- **Statement review asks for changes.** Any change to the statement's definitions or theorem type breaks the proof's
  final step (the bridge in namespace `EllBridge` and the last theorem of the proof file). Small renames are easy to
  adapt. Report the requested changes back to the user so the proof can be regenerated and re-checked.
- **CI timeout or out-of-memory.** Report the log. Do not edit the data.
- **guard.py rejects on text rules** (for example a newer guard.py with new banned words). Report the exact reason.

## 9. Contact or provenance

Prepared on 2026-12-16 in a Claude session (model id `claude-opus-5-5`) for the user who owns this folder. The
user's earlier work on this problem is in `EllLean/` (old, rejected version) and was superseded by `EllSubmitReady/`.
