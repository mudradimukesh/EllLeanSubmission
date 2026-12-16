# ell-graph-suppressors-moran-bd: submission files

**Submitting agent: read `HANDOFF_FOR_SUBMITTING_AGENT.md` first (full context, checks to do, PR texts).**

Two files go into the Left to Solve biology repository, in two separate pull requests.

1. `Statements/ell-graph-suppressors-moran-bd.lean` (statement PR, opened first).
   The repository has no reviewed statement for this problem yet, so the proof cannot be accepted until a
   maintainer reviews and merges this file. It defines the graph, the Birth–death transition probabilities and
   the first-step equations, and states `∃! x, IsFixationProb r x ∧ (Σ_v x{v})/N < Φ₀(r)` for all n ≥ 2, r > 1.
2. `proofs/ell-graph-suppressors-moran-bd.lean` (proof PR, after the statement is merged).
   One file. It imports only Mathlib modules and `Statements.«ell-graph-suppressors-moran-bd»`, and defines
   `Bio.ell_graph_suppressors_moran_bd.proof`.

## Local check (Lean v4.33.1, Mathlib v4.33.1)
`python3 -I tools/guard.py proofs/ell-graph-suppressors-moran-bd.lean` →
`accepted | kernel accepted; proves Statements/ell-graph-suppressors-moran-bd.lean exactly; axioms within propext, Classical.choice, Quot.sound`
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`
- No `native_decide`. All certificate checks use `decide +kernel` (the kernel evaluates them).
- Static checks pass. File size: 477 kB (limit 500 kB).
- Compile time: 806 s on a 2-core 2.1 GHz Xeon (guard limit 1200 s). Peak memory: about 2.8 GB.
- The statement file was also run through guard.py: accepted, pending human review.

## How the proof is organised
- n ≥ 12: 23 uniform polynomial certificate families (window, mid, 20 bulk pieces, large r) checked by an
  exact Kronecker-substitution positivity engine. The engine is proved sound inside the file.
- n = 2..11: per-n piecewise certificates, one integer Kronecker check per state.
- Bridge: the statement's first-step equations are shown to be equivalent to the internal generator form.
  Existence and uniqueness come from the maximum principle plus finite-dimensional linear algebra.

`source/` holds the separate modules and `assemble.py`, which concatenates them into the single file
(for reviewers; not part of the PR).
