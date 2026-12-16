# ell-graph suppression proof — progress log (for resuming)

## Certificate method (rigorous, per n)
- psi(s) = r^{-m} * P_{ab}(i/n, j/n), P quadratic per hub config (a,b), 13 params
  (names order: a1,a2,a3 | b0..b5 | c0..c3; P00 has zero constant so psi(ext)=0; P01(x,y)=P10(y,x)).
- Need: -L psi >= D r^{-m} on all transient states; P11(1,1) >= 0; sum over starts of P < 0.
  Then q(S) <= psi(S) (maximum principle) so N*Qcal < 0, hence Phi_ell < Phi_0.
- Residual at state s (scaled rates from chain.py): R_s(r) = A_s.th + a0_s + r*B_s.th, linear in r.
- Exact r=1 solution: theta1 = D/(n(n+3)) (P = (a+b-x-y)/(n+3)). Exact first-order solution theta' is rational in n
  (see r1sym2.py; bound slope -6(n-1)(n+1)/(3n^3+22n^2+51n+20)).
- Leading order as n->inf at fixed r: p_b0 = 1/(2r-1), p_a1 = -1/(2r-1) forced (corner degenerate).
- Determinant roots lie on |r|=1 near N-th roots of unity, so the Taylor radius in r-1 is about 2*pi/N (window).

## Code
- fullr2.py: integer/vectorized per-n all-r certification (first piece exact at r=1, mid pieces with r-linear theta and
  Bernstein-quadratic residual, inf piece in s=1/r with implicit equalities). Writes cert2_n{n}.pkl.
- verify_cert.py --v2 n ... : independent exact verifier (uses chain.transitions directly).
- Logs: f2_even.log, f2_odd.log (jobs: python3 fullr2.py 54 140 2 / 53 139 2).
- Certified so far: n = 17..52 (N = 36..106), still running. Exact results for N <= 34 from the earlier
  determinant certificate (submission/run.py; certify.py).
- Verified by independent verifier: n=17 (both formats). TODO: run verify_cert.py --v2 on all cert2 files.

## Uniform-in-n attempt (in progress)
- unif.py / unif_lp.py / unif_exact.py: theta = e*phi + e^2*chi + e^3*omega (e=1/n) at fixed r, Bernstein positivity in
  (x,y,e) on outer boxes {x>=K e}, plus inner lattice points i,j<K. The float LP at r=2, K=4, e0=1/30 is FEASIBLE
  (slack 0), but the exact solve fails on degeneracy (implicit equalities at e=0 corner; tolerance issues).
  Next: impose the forced equalities analytically (p_b0=1/(2r-1), p_a1=-p_b0, and so on), divide out vanishing powers of e,
  then solve exactly. Window r->1 and r->inf need their own families (s=(r-1)N scaling; s=1/r).

## Also found
- Two-channel decomposition: c(n,r) = n + q_hub/q_clique > 0; c_inf(r) = 3(2r-1)/((4r-3)(4r-1)); q_clique -> -2/(r(2r-1)).
- (r+1)^{n+1} factor comes from the D=0 states at r=-1.

## Update (overnight)
- unif2.py (fast builder) + sweep_bulk.py: UNIFORM certificates for all n>=30 covering r in [1.05,12] (files uc_*_30.pkl).
  Narrow intervals also work at r=30,100 (width 1). Wide intervals fail at large r (u-linear theta).
- unif_inf.py (s=1/r family): currently infeasible; diagnosing.
- Window r in (1,1.05] for n>=30: not yet done.
- fullr2.py now has anchored pieces (theta1 + u(phi+u psi)) for r<1.1; verify_cert.py supports 'anch'.

## Update 2
- Per-n: certified n=17..61 (N up to 124); fullr2 restarted with an anchored first piece (fixes the n=62 stall). Jobs: 62..140 even, 63..139 odd.
- UNIFORM (all n>=30, exact):
  * bulk r in [1.05,12]: uc_*_30.pkl (sweep_bulk.log); narrow intervals also work at r=30,100.
  * window r in (1, 1+2/n]: unif_win.py sigma in [0,2] OK (LEV=1: forced e^0 vanishing, imposed as equalities). File ucwin_0.00_2.00_30.pkl.
  * window sigma in [2,4]: infeasible (JO=2). sigma<=6 infeasible even with JO=4.
- STILL MISSING for an all-n proof: (a) the intermediate region r in [1+2/n, 1.05] for n>=30 (needs a (t=r-1, rho=e/t) family);
  (b) r >= 12 up to infinity for n>=30 (unif_inf.py s-family infeasible; narrow fixed-r intervals work, so only r->inf is open);
  (c) independent verification of all uniform certificates; (d) verify all per-n certificates (verify_cert.py is slow; needs vectorizing).

## Update 3: full coverage reached (computer-assisted proof, pending independent review)
- N<=34 (n<=16): determinant certificates (submission/run.py N=6..28; big32/big34 logs; N=30 per README).
- n=17..29 (N=36..60): per-n certificates cert2_n*.pkl, all independently verified (verify_18_29.log; n=17 earlier).
- n>=30 (N>=62), all r>1, by uniform certificates (exact LP solutions; all rows checked exactly by the builder):
  * window r in (1,1+3/n]: ucwin_0.00_3.00_30.pkl (unif_win.py, LEV=1)
  * mid r in [1+3/n,1.05]: ucmid_0.050_0.333.pkl (unif_mid.py, solve_exact2)
  * bulk r in [1.05,12]: 16 sweep pieces uc_*_30.pkl (unif2.py; coverage chain checked)
  * large r>=12: ucinf_12.000_30.pkl (unif_inf.py with 1/(1+e) factor, solve_exact3)
- Cross-checks: residual formula identity RES == chain (res_identity2.py, rigorous by degree count);
  bulk piece [2,2.25] re-verified by the independent sympy builder (crosscheck_bulk.py); 116 in-domain exact
  spot checks on the true chain (spot_uniform.py; the 4 "failures" were test points outside the mid box).
- TODO: fully independent verifier for the window/mid/inf families; clean write-up.

## Update 4: all uniform certificates independently verified
- verify_uniform.py (sympy polynomials + sympy Bernstein; no ufast/LP code): window, mid, large-r, and all 16 bulk pieces VERIFIED.
- Status: complete computer-assisted proof for every N (N<=34 determinant certs; N=36..60 per-n certs (independently verified);
  N>=62 uniform certs (independently verified)). Remaining: human review and a clean write-up; Lean formalization of the reduction
  beyond the algebra already checked.

## Lean formalization (started 2026-12-16)
Files: lean/EllFormal/Core.lean, lean/EllFormal/Ell.lean ; compile with lean/lc.sh <Module> (outputs build/EllFormal/*.olean).
DONE (no sorry):
- Core: Bd process on any finite graph (FGraph), generator, temperature identity gen_mpot, min_principle,
  fixation_unique, certificate_bound, suppression_of_certificate.
- Ell: the ℓ-graph G n, degrees, temperatures, connectivity, exact lumping gen_lump onto (cA,cB,hA,hB) with LG,
  and suppression_of_lumped_cert (lumped certificate P => Phi_ell < Phi0).
  Relation to the Python certificates: P_lean = (n-1) * P_chain; the condition is equivalent to residual >= 0 (chain units).
TODO: certificate layer: (a) per-n checker + soundness (+ native_decide) for n=17..29 (quadratic ansatz pieces);
(b) table certificates for n=2..16 (need generating); (c) uniform n>=30: verified multivariate polynomials + Bernstein.

## Lean formalisation — COMPLETE (Dec 16)
Modules (lean/EllFormal, compile in order with lean/lc.sh): Core, Ell, Resid, Poly, ResPoly, CertN, DataN,
CertU, DataU, UnifMain, N2..N29, UData, Main.
* Main.lean: `ell_graph_suppressor (n ≥ 2) (r > 1) (x) (hx : IsFixation)` and
  `ell_graphs_are_suppressors` (∃! fixation function + strict inequality; needs FiniteDimensional import).
* Axioms: propext, Classical.choice, Quot.sound + 29 native_decide axioms (N2..N29 chk, UData.chk). No sorry.
* Per-n data: lean/data/n{n}.txt from lean_export.py (tables n≤16 from tcert_n*.pkl, θ-form n=17..29 from cert2).
  tablecert.py now uses highs-ipm (dual simplex hung on infeasible LPs at n=9).
* Uniform data: lean/data/u_*.txt from lean_export_u.py (19 families). Full uniform check 78 s native.
* Box test = y/(1+y) substitution (equivalent to Bernstein coefficients), with ptrim + auto degrees.
