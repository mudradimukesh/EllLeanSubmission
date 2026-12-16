import EllFormal.CertNK

/-!
# Fast per-`n` certificates: one Kronecker integer per state

For a piece with variable `v ∈ [a/q, b/q]`, every state's residual `R_s(v)` is a polynomial of degree `≤ 4`; its
box-transform `H_s(y) = (q(1+y))^4 R_s((a+by)/(q(1+y)))` is evaluated at `y = B = 2^w` by integer arithmetic only,
and the base-`B` digits are checked.
-/

open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false

noncomputable section
namespace PC
open Coef

@[simp] lemma realZero : (Coef.zero : ℝ) = 0 := rfl

section Gen
variable {R : Type} [Coef R]

/-- `Σ_k c_k U^k Z^(d-k)` -/
def homd (U Z : R) : ℕ → List ℤ → R
  | _, [] => Coef.zero
  | d, [c] => Coef.mul (Coef.ofInt c) (rpow Z d)
  | d, c :: c' :: cs => Coef.add (Coef.mul (Coef.ofInt c) (rpow Z d)) (Coef.mul U (homd U Z (d - 1) (c' :: cs)))

/-- the majorant version of `resGH` (absolute weights, `+` for `-`) -/
def resAbs (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) : R :=
  let p := P i j a b
  let S : ℤ := n + 1
  let H : ℤ := 2 * n
  let ni : ℤ := ((n - i : ℕ) : ℤ)
  let nj : ℤ := ((n - j : ℕ) : ℤ)
  let a' : ℤ := a
  let b' : ℤ := b
  let na : ℤ := ((1 - a : ℕ) : ℤ)
  let nb : ℤ := ((1 - b : ℕ) : ℤ)
  let up : ℤ → R → R := fun w t => Coef.mul (ofInt (w.natAbs : ℤ)) (Coef.add (Coef.mul rN p) (Coef.mul rD t))
  let dn : ℤ → R → R := fun w t => Coef.mul (ofInt (w.natAbs : ℤ)) (Coef.add (Coef.mul rD p) (Coef.mul rN t))
  Coef.add (Coef.add (Coef.add (Coef.add (Coef.add (Coef.add (Coef.add (Coef.add
    (up (ni * ((i + j) * S + a' * H)) (P (i + 1) j a b))
    (up (nj * ((i + j) * S + b' * H)) (P i (j + 1) a b)))
    (if a = 0 then up (i * S + b' * H) (P i j 1 b) else Coef.zero))
    (if b = 0 then up (j * S + a' * H) (P i j a 1) else Coef.zero))
    (dn (i * ((ni + nj) * S + na * H)) (P (i - 1) j a b)))
    (dn (j * ((ni + nj) * S + nb * H)) (P i (j - 1) a b)))
    (if a = 1 then dn (ni * S + nb * H) (P i j 0 b) else Coef.zero))
    (if b = 1 then dn (nj * S + na * H) (P i j a 0) else Coef.zero))
    (Coef.mul cD (Coef.mul rD (ofInt ((n * (a' + b') - i - j : ℤ).natAbs : ℤ))))

lemma ev_homd (xs : List ℝ) (U Z : R) : ∀ (d : ℕ) (c : List ℤ),
    ev xs (homd U Z d c) = homd (R := ℝ) (ev xs U) (ev xs Z) d c
  | _, [] => by simp [homd]
  | d, [c] => by simp only [homd, ev_mul, ev_ofInt, ev_rpow, realMul, realOfInt, rpow_real]
  | d, c :: c' :: cs => by simp only [homd, ev_add, ev_mul, ev_ofInt, ev_rpow, ev_homd xs U Z (d - 1) (c' :: cs),
      realAdd, realMul, realOfInt, rpow_real]

set_option maxHeartbeats 2000000 in
lemma ev_resGH_map (xs : List ℝ) (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) :
    ev xs (resGH n i j a b rN rD cD P) =
      resGH (R := ℝ) n i j a b (ev xs rN) (ev xs rD) (ev xs cD) (fun i j a b => ev xs (P i j a b)) := by
  unfold resGH
  split_ifs <;> simp only [ev_sub, ev_add, ev_mul, ev_neg, ev_ofInt, ev_zero, realAdd, realMul, realOfInt, realZero,
    sub, realNeg] <;> ring

set_option maxHeartbeats 2000000 in
lemma ev_resAbs_map (xs : List ℝ) (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) :
    ev xs (resAbs n i j a b rN rD cD P) =
      resAbs (R := ℝ) n i j a b (ev xs rN) (ev xs rD) (ev xs cD) (fun i j a b => ev xs (P i j a b)) := by
  unfold resAbs
  split_ifs <;> simp only [ev_add, ev_mul, ev_ofInt, ev_zero, realAdd, realMul, realOfInt, realZero] <;> ring
end Gen

lemma homd_real (U Z : ℝ) (hZ : Z ≠ 0) : ∀ (d : ℕ) (c : List ℤ), c.length ≤ d + 1 →
    homd U Z d c = Z ^ d * hor (U / Z) [] c
  | _, [], _ => by simp [homd]
  | d, [c], _ => by simp [homd, rpow_real]; ring
  | d, c :: c' :: cs', h => by
    have hd : 1 ≤ d := by simp at h; omega
    have ih := homd_real U Z hZ (d - 1) (c' :: cs') (by simp at h ⊢; omega)
    rw [homd, ih]
    simp only [realAdd, realMul, realOfInt, rpow_real, hor_cons, ev_intE]
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

/-! ### domination and shape of the abstract transformed residual (in `NL 1`) -/

lemma dom_homd (m : ℕ) (U U' Z Z' : NL m) (hU : Dom m U U') (hZ : Dom m Z Z') : ∀ (d : ℕ) (c : List ℤ),
    Dom m (homd U Z d c) (homd U' Z' d (c.map fun x => (x.natAbs : ℤ)))
  | _, [] => dom_zero m
  | d, [c] => by
    simp only [homd, List.map_cons, List.map_nil]
    exact dom_mul m _ _ _ _ (dom_ofInt m c) (dom_rpow m _ _ hZ d)
  | d, c :: c' :: cs => by
    simp only [homd, List.map_cons]
    have := dom_homd m U U' Z Z' hU hZ (d - 1) (c' :: cs)
    simp only [List.map_cons] at this
    exact dom_add m _ _ _ _ (dom_mul m _ _ _ _ (dom_ofInt m c) (dom_rpow m _ _ hZ d)) (dom_mul m _ _ _ _ hU this)

set_option maxHeartbeats 2000000 in
lemma dom_res (m n i j a b : ℕ) (rN rN' rD rD' cD cD' : NL m) (P P' : ℕ → ℕ → ℕ → ℕ → NL m)
    (hN : Dom m rN rN') (hD : Dom m rD rD') (hc : Dom m cD cD') (hP : ∀ i j a b, Dom m (P i j a b) (P' i j a b)) :
    Dom m (resGH n i j a b rN rD cD P) (resAbs n i j a b rN' rD' cD' P') := by
  have up : ∀ (w : ℤ) (t t' : NL m), Dom m t t' →
      Dom m (Coef.mul (ofInt w) (sub (Coef.mul rN (P i j a b)) (Coef.mul rD t)))
        (Coef.mul (ofInt (w.natAbs : ℤ)) (Coef.add (Coef.mul rN' (P' i j a b)) (Coef.mul rD' t'))) := by
    intro w t t' ht
    exact dom_mul m _ _ _ _ (dom_ofInt m w) (dom_add m _ _ _ _ (dom_mul m _ _ _ _ hN (hP i j a b))
      (dom_neg m _ _ (dom_mul m _ _ _ _ hD ht)))
  have dn : ∀ (w : ℤ) (t t' : NL m), Dom m t t' →
      Dom m (Coef.mul (ofInt w) (sub (Coef.mul rD (P i j a b)) (Coef.mul rN t)))
        (Coef.mul (ofInt (w.natAbs : ℤ)) (Coef.add (Coef.mul rD' (P' i j a b)) (Coef.mul rN' t'))) := by
    intro w t t' ht
    exact dom_mul m _ _ _ _ (dom_ofInt m w) (dom_add m _ _ _ _ (dom_mul m _ _ _ _ hD (hP i j a b))
      (dom_neg m _ _ (dom_mul m _ _ _ _ hN ht)))
  unfold resGH resAbs
  simp only []
  apply dom_add m _ _ _ _ _ (dom_neg m _ _ (dom_mul m _ _ _ _ hc (dom_mul m _ _ _ _ hD (dom_ofInt m _))))
  refine dom_add m _ _ _ _ (dom_add m _ _ _ _ (dom_add m _ _ _ _ (dom_add m _ _ _ _ (dom_add m _ _ _ _
    (dom_add m _ _ _ _ (dom_add m _ _ _ _ (up _ _ _ (hP _ _ _ _)) (up _ _ _ (hP _ _ _ _))) ?_) ?_)
    (dn _ _ _ (hP _ _ _ _))) (dn _ _ _ (hP _ _ _ _))) ?_) ?_
  · split_ifs
    · exact up _ _ _ (hP _ _ _ _)
    · exact dom_zero m
  · split_ifs
    · exact up _ _ _ (hP _ _ _ _)
    · exact dom_zero m
  · split_ifs
    · exact dn _ _ _ (hP _ _ _ _)
    · exact dom_zero m
  · split_ifs
    · exact dn _ _ _ (hP _ _ _ _)
    · exact dom_zero m


lemma shape_homd (m : ℕ) (U Z : NL m) (hU : Shape m [1] U) (hZ : Shape m [1] Z) : ∀ (d : ℕ) (c : List ℤ),
    c.length ≤ d + 1 → Shape m [d] (homd U Z d c)
  | _, [], _ => shape_zero m _
  | d, [c], _ => by
    simp only [homd]
    have := shape_mul m [] _ _ _ (shape_ofInt m [] c) (shape_rpow m 0 Z (by simpa [Ex.unitv] using hZ) d)
    simpa [psum_nil_left] using this
  | d, c :: c' :: cs, h => by
    simp only [homd]
    have h1 : Shape m [d] (Coef.mul (Coef.ofInt c) (rpow Z d)) := by
      have := shape_mul m [] _ _ _ (shape_ofInt m [] c) (shape_rpow m 0 Z (by simpa [Ex.unitv] using hZ) d)
      simpa [psum_nil_left] using this
    have hd : 1 ≤ d := by simp at h; omega
    have ih := shape_homd m U Z hU hZ (d - 1) (c' :: cs) (by simp at h ⊢; omega)
    have h2 := shape_mul m _ _ _ _ hU ih
    have : Ex.psum [1] [d - 1] = [d] := by simp [Ex.psum]; omega
    rw [this] at h2
    exact shape_add m _ _ _ h1 h2

set_option maxHeartbeats 2000000 in
lemma shape_res (m n i j a b : ℕ) (rN rD cD : NL m) (P : ℕ → ℕ → ℕ → ℕ → NL m)
    (hN : Shape m [1] rN) (hD : Shape m [1] rD) (hc : Shape m [3] cD) (hP : ∀ i j a b, Shape m [3] (P i j a b)) :
    Shape m [4] (resGH n i j a b rN rD cD P) := by
  have e13 : Ex.psum [1] [3] = [4] := rfl
  have e31 : Ex.psum [3] [1] = [4] := rfl
  have hsub : ∀ x y : NL m, Shape m [4] x → Shape m [4] y → Shape m [4] (sub x y) :=
    fun x y hx hy => shape_add m _ _ _ hx (shape_neg m _ _ hy)
  have hw : ∀ (w : ℤ) (x : NL m), Shape m [4] x → Shape m [4] (Coef.mul (ofInt w) x) := by
    intro w x hx; have := shape_mul m [] _ _ _ (shape_ofInt m [] w) hx; simpa [psum_nil_left] using this
  have hm1 : ∀ (r t : NL m), Shape m [1] r → Shape m [3] t → Shape m [4] (Coef.mul r t) := by
    intro r t hr ht; have := shape_mul m _ _ _ _ hr ht; rwa [e13] at this
  have up : ∀ (w : ℤ) (t : NL m), Shape m [3] t →
      Shape m [4] (Coef.mul (ofInt w) (sub (Coef.mul rN (P i j a b)) (Coef.mul rD t))) :=
    fun w t ht => hw w _ (hsub _ _ (hm1 _ _ hN (hP i j a b)) (hm1 _ _ hD ht))
  have dn : ∀ (w : ℤ) (t : NL m), Shape m [3] t →
      Shape m [4] (Coef.mul (ofInt w) (sub (Coef.mul rD (P i j a b)) (Coef.mul rN t))) :=
    fun w t ht => hw w _ (hsub _ _ (hm1 _ _ hD (hP i j a b)) (hm1 _ _ hN ht))
  have hz : Shape m [4] (Coef.zero : NL m) := shape_zero m _
  have hDt : Shape m [4] (Coef.mul cD (Coef.mul rD (ofInt (n * ((a : ℤ) + b) - i - j)))) := by
    have h1 : Shape m [1] (Coef.mul rD (ofInt (n * ((a : ℤ) + b) - i - j))) := by
      have := shape_mul m _ _ _ _ hD (shape_ofInt m [] (n * ((a : ℤ) + b) - i - j)); simpa [psum_nil_right] using this
    have := shape_mul m _ _ _ _ hc h1; rwa [e31] at this
  unfold resGH
  simp only []
  refine hsub _ _ ?_ hDt
  refine shape_add m _ _ _ (shape_add m _ _ _ (shape_add m _ _ _ (shape_add m _ _ _ (shape_add m _ _ _
    (shape_add m _ _ _ (shape_add m _ _ _ (up _ _ (hP _ _ _ _)) (up _ _ (hP _ _ _ _))) ?_) ?_)
    (dn _ _ (hP _ _ _ _))) (dn _ _ (hP _ _ _ _))) ?_) ?_
  all_goals split_ifs
  all_goals first | exact hz | exact up _ _ (hP _ _ _ _) | exact dn _ _ (hP _ _ _ _)


/-! ### pieces -/

structure PieceF where
  inf : Bool
  bx : Bx
  L : ℤ
  w : ℕ
  d : ℕ
  tab : List (List ℤ)
  md : ℕ := 0
  an : ℤ := 0
  m : ℕ := 0
  bc : ℤ
  bk : ℕ
  bQ : List ℤ
  dQ : ℤ

namespace PieceF
variable (pc : PieceF)

def slc (i j a b : ℕ) : List ℤ := ((pc.tab.getD i []).drop (((j - i) * 4 + (2 * a + b)) * pc.d)).take pc.d
def rawF (i j a b : ℕ) : List ℤ :=
  if pc.md = 1 then (((pc.m : ℤ) * a - i + pc.m * b - j) * pc.an - (pc.slc i j a b).sum) :: pc.slc i j a b
  else if pc.md = 2 then 0 :: pc.slc i j a b else pc.slc i j a b
def raw (i j a b : ℕ) : List ℤ := if i < j ∨ (i = j ∧ a ≤ b) then pc.rawF i j a b else pc.rawF j i b a
def rawA (i j a b : ℕ) : List ℤ := (pc.raw i j a b).map fun x => (x.natAbs : ℤ)
def BB : ℤ := 2 ^ pc.w
def UZ : ℤ := pc.bx.a + pc.bx.b * pc.BB
def ZZ : ℤ := pc.bx.q * (1 + pc.BB)
def Ut : ℤ := (pc.bx.a.natAbs : ℤ) + (pc.bx.b.natAbs : ℤ)
def Zt : ℤ := (pc.bx.q.natAbs : ℤ) * (1 + 1)
def KZ (n i j a b : ℕ) : ℤ :=
  resGH (R := ℤ) n i j a b (if pc.inf then pc.ZZ else pc.UZ) (if pc.inf then pc.UZ else pc.ZZ)
    (pc.L * rpow pc.ZZ 3) (fun i j a b => homd pc.UZ pc.ZZ 3 (pc.raw i j a b))
def MZ (n i j a b : ℕ) : ℤ :=
  resAbs (R := ℤ) n i j a b (if pc.inf then pc.Zt else pc.Ut) (if pc.inf then pc.Ut else pc.Zt)
    ((pc.L.natAbs : ℤ) * rpow pc.Zt 3) (fun i j a b => homd pc.Ut pc.Zt 3 (pc.rawA i j a b))
def stOK (n i j a b : ℕ) : Bool :=
  decide (0 ≤ pc.KZ n i j a b) && decide (2 * pc.MZ n i j a b < 2 ^ pc.w) &&
    smallDigits pc.w 4 (pc.KZ n i j a b).toNat 5

def Pf (n i j a b : ℕ) : Ex := if i ≤ n ∧ j ≤ n ∧ a ≤ 1 ∧ b ≤ 1 then ex1 0 (pc.raw i j a b) else .c 0
def bnd (n : ℕ) : Ex :=
  .add (.add (.mul (.c n) (.add (pc.Pf n 1 0 0 0) (pc.Pf n 0 1 0 0))) (pc.Pf n 0 0 1 0)) (pc.Pf n 0 0 0 1)
def bz (n : ℕ) : Ex := .add (pc.bnd n) (.mul (rpow (.add (.c (-pc.bc)) (.v 0)) pc.bk) (ex1 0 pc.bQ))

def chk (n : ℕ) : Bool :=
  decide (0 < pc.L) && decide (0 < pc.dQ) && decide (0 < pc.bx.q) && decide (0 ≤ pc.bx.a) &&
  decide (pc.bx.a < pc.bx.b) && decide (1 ≤ pc.w) &&
  decide (pc.d ≤ 3) &&
  (pc.raw 0 0 0 0).all (fun c => decide (c = 0)) &&
  kcheck [pc.bx] (pc.Pf n n n 1 1) &&
  decide (pc.bk = 0 ∨ (if pc.inf then pc.bc ≤ 0 else pc.bc ≤ 1)) &&
  kcheck [pc.bx] (pc.bz n) && kcheck [pc.bx] (.neg (pc.bz n)) &&
  kcheck [pc.bx] (exs (.mul (.c pc.dQ) (ex1 0 pc.bQ)) (.c 1)) &&
  (transient n).all fun s => !(s.1 < s.2.1 ∨ (s.1 = s.2.1 ∧ s.2.2.1 ≤ s.2.2.2)) || pc.stOK n s.1 s.2.1 s.2.2.1 s.2.2.2

end PieceF

def chkCoverF : List PieceF → ℤ → ℤ → Bool
  | [], _, _ => false
  | pc :: ps, num, den =>
    decide (0 < pc.bx.q) &&
    if pc.inf then ps.isEmpty && decide (pc.bx.a = 0) && decide (pc.bx.q * den ≤ pc.bx.b * num) && decide (0 < num)
    else decide (pc.bx.a * den ≤ num * pc.bx.q) && chkCoverF ps pc.bx.b pc.bx.q

def chkNF (n : ℕ) (ps : List PieceF) : Bool :=
  decide (2 ≤ n) && chkCoverF ps 1 1 && ps.all (fun pc => pc.chk n)

theorem chkNF_of {n : ℕ} {ps : List PieceF} (h1 : (decide (2 ≤ n) && chkCoverF ps 1 1) = true)
    (h2 : ps.all (fun pc => pc.chk n) = true) : chkNF n ps = true := by
  unfold chkNF; rw [h1, h2]; rfl


/-! ### soundness of the per-state check -/

lemma ev_ex1_0 (x : ℝ) : ∀ l : List ℤ, ev [x] (ex1 0 l) = hor x [] l
  | [] => by simp [ex1]
  | a :: l => by
    simp only [ex1, ev_addE, ev_mulE, ev_c, ev_v, List.getD_cons_zero, ev_ex1_0 x l, hor_cons, ev_intE]

lemma rpow_int (z : ℤ) : ∀ k, (rpow z k : ℤ) = z ^ k
  | 0 => by simp [rpow]; rfl
  | k + 1 => by simp only [rpow, rpow_int z k, pow_succ]; rfl

lemma hor_nil_list (x : ℝ) (l : List ℤ) (h : ∀ c ∈ l, c = 0) : hor x [] l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [hor_cons, h a (by simp), ih (fun c hc => h c (by simp [hc]))]

lemma getD_mem_or {α : Type} : ∀ (l : List α) (i : ℕ) (d : α), l.getD i d ∈ l ∨ l.getD i d = d
  | [], _, _ => by simp
  | a :: l, 0, d => by simp
  | a :: l, i + 1, d => by
    rw [List.getD_cons_succ]
    rcases getD_mem_or l i d with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h

namespace PieceF
variable (pc : PieceF)

lemma raw_symm (i j a b : ℕ) : pc.raw i j a b = pc.raw j i b a := by
  unfold raw
  by_cases h1 : i < j
  · simp [h1, show ¬ j < i by omega, show ¬ j = i by omega]
  · by_cases h2 : i = j
    · subst h2
      by_cases h3 : a ≤ b
      · by_cases h4 : b ≤ a
        · have : a = b := by omega
          subst this; rfl
        · simp [h3, h4]
      · simp [h3, show b ≤ a by omega]
    · simp [h1, h2, show j < i by omega]

/-- the real-variable residual tree of a state (variable `x₀ = v`) -/
def tree (n i j a b : ℕ) : Ex :=
  resGH (R := Ex) n i j a b (if pc.inf then .c 1 else .v 0) (if pc.inf then .v 0 else .c 1) (.c pc.L)
    (fun i j a b => ex1 0 (pc.raw i j a b))

noncomputable def Pcx (x : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j a b => hor x [] (pc.raw i j a b) / pc.L

lemma ev_tree (n i j a b : ℕ) (x : ℝ) (hL : (pc.L : ℝ) ≠ 0) (hx : pc.inf → x ≠ 0) :
    ev [x] (pc.tree n i j a b) = pc.L * (if pc.inf then x else 1) *
      resChain n (if pc.inf then x⁻¹ else x) (pc.Pcx x) i j a b := by
  unfold tree
  have hrD : ev [x] (if pc.inf then Ex.v 0 else Ex.c 1) ≠ 0 := by
    split_ifs with h
    · simpa using hx h
    · simp
  rw [ev_resGH [x] n i j a b _ _ _ _ (pc.L : ℝ) (pc.Pcx x) (fun i j a b => by
      rw [ev_ex1_0]; simp only [Pcx]; field_simp) (by simp) hrD]
  split_ifs with h <;> simp [div_eq_mul_inv]


/-- local hypotheses on a piece used by the per-state argument -/
structure Good (pc : PieceF) : Prop where
  hL : 0 < pc.L
  hq : 0 < pc.bx.q
  ha : 0 ≤ pc.bx.a
  hab : pc.bx.a < pc.bx.b
  hw : 1 ≤ pc.w
  hlen : ∀ i j a b, (pc.raw i j a b).length ≤ 4

set_option maxHeartbeats 4000000 in
theorem state_halfopen (hg : Good pc) (n i j a b : ℕ) (hst : pc.stOK n i j a b = true) (x : ℝ)
    (hx1 : (pc.bx.a : ℝ) / pc.bx.q ≤ x) (hx2 : x < (pc.bx.b : ℝ) / pc.bx.q) (hxp : pc.inf → 0 < x) :
    0 ≤ ev [x] (pc.tree n i j a b) := by
  obtain ⟨hL, hq, ha, hab, hw, hlen⟩ := hg
  unfold stOK at hst
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨hK0, hM⟩, hsd⟩ := hst
  have hq' : (0 : ℝ) < pc.bx.q := by exact_mod_cast hq
  have hL' : (0 : ℝ) < pc.L := by exact_mod_cast hL
  -- abstract polynomials in NL 1
  let Ua : NL 1 := Coef.add (Coef.ofInt pc.bx.a) (Coef.mul (Coef.ofInt pc.bx.b) (xv 1 0))
  let Za : NL 1 := Coef.mul (Coef.ofInt pc.bx.q) (Coef.add (Coef.ofInt 1) (xv 1 0))
  let Ut' : NL 1 := Coef.add (Coef.ofInt (pc.bx.a.natAbs : ℤ)) (Coef.mul (Coef.ofInt (pc.bx.b.natAbs : ℤ)) (xv 1 0))
  let Zt' : NL 1 := Coef.mul (Coef.ofInt (pc.bx.q.natAbs : ℤ)) (Coef.add (Coef.ofInt 1) (xv 1 0))
  let rNa : NL 1 := if pc.inf then Za else Ua
  let rDa : NL 1 := if pc.inf then Ua else Za
  let rNt : NL 1 := if pc.inf then Zt' else Ut'
  let rDt : NL 1 := if pc.inf then Ut' else Zt'
  let cDa : NL 1 := Coef.mul (Coef.ofInt pc.L) (rpow Za 3)
  let cDt : NL 1 := Coef.mul (Coef.ofInt (pc.L.natAbs : ℤ)) (rpow Zt' 3)
  let Pa : ℕ → ℕ → ℕ → ℕ → NL 1 := fun i j a b => homd Ua Za 3 (pc.raw i j a b)
  let Pt : ℕ → ℕ → ℕ → ℕ → NL 1 := fun i j a b => homd Ut' Zt' 3 (pc.rawA i j a b)
  set G := resGH n i j a b rNa rDa cDa Pa with hG
  set Gt := resAbs n i j a b rNt rDt cDt Pt with hGt
  have hxv : Dom 1 (xv 1 0) (xv 1 0) := dom_self_of_nonneg 1 _ (leaves_xv 1 0)
  have hone : Dom 1 (Coef.ofInt 1 : NL 1) (Coef.ofInt 1) := by simpa using dom_ofInt 1 1
  have dU : Dom 1 Ua Ut' := dom_add 1 _ _ _ _ (dom_ofInt 1 _) (dom_mul 1 _ _ _ _ (dom_ofInt 1 _) hxv)
  have dZ : Dom 1 Za Zt' := dom_mul 1 _ _ _ _ (dom_ofInt 1 _) (dom_add 1 _ _ _ _ hone hxv)
  have hdom : Dom 1 G Gt := by
    apply dom_res
    · simp only [rNa, rNt]; split_ifs <;> assumption
    · simp only [rDa, rDt]; split_ifs <;> assumption
    · exact dom_mul 1 _ _ _ _ (dom_ofInt 1 _) (dom_rpow 1 _ _ dZ 3)
    · intro i j a b; exact dom_homd 1 _ _ _ _ dU dZ 3 _
  have hGt0 := dom_nonneg 1 G Gt hdom
  -- shapes
  have sU : Shape 1 [1] Ua := by
    have h1 := shape_mul 1 [] _ _ _ (shape_ofInt 1 [] pc.bx.b) (shape_xv 1 0)
    rw [psum_nil_left] at h1
    exact shape_add 1 _ _ _ (shape_ofInt 1 _ _) (by simpa [Ex.unitv] using h1)
  have sZ : Shape 1 [1] Za := by
    have h1 := shape_add 1 _ _ _ (shape_ofInt 1 (Ex.unitv 0) 1) (shape_xv 1 0)
    have := shape_mul 1 [] _ _ _ (shape_ofInt 1 [] pc.bx.q) h1
    rw [psum_nil_left] at this; simpa [Ex.unitv] using this
  have hshape : Shape 1 [4] G := by
    apply shape_res
    · simp only [rNa]; split_ifs <;> assumption
    · simp only [rDa]; split_ifs <;> assumption
    · have := shape_mul 1 [] _ _ _ (shape_ofInt 1 [] pc.L) (shape_rpow 1 0 Za (by simpa [Ex.unitv] using sZ) 3)
      simpa [psum_nil_left] using this
    · intro i j a b; exact shape_homd 1 Ua Za sU sZ 3 _ (by have := hlen i j a b; omega)
  -- evaluations
  have e1 : ([(1 : ℝ)] : List ℝ).length = 1 := rfl
  have hMeq : evZ 1 [1] Gt = pc.MZ n i j a b := by
    have h1 := evZ_cast 1 [1] Gt
    simp only [List.map_cons, List.map_nil, Int.cast_one] at h1
    rw [hGt, ev_resAbs_map] at h1
    have h2 := ev_resAbs_map (R := ℤ) [] n i j a b (if pc.inf then pc.Zt else pc.Ut) (if pc.inf then pc.Ut else pc.Zt)
      ((pc.L.natAbs : ℤ) * rpow pc.Zt 3) (fun i j a b => homd pc.Ut pc.Zt 3 (pc.rawA i j a b))
    simp only [ev_intE] at h2
    have eU : ev [(1 : ℝ)] Ut' = (pc.Ut : ℝ) := by
      simp only [Ut']; rw [ev_Ua 1 _ e1 _ _ 0 (by norm_num)]; simp [Ut]
    have eZ : ev [(1 : ℝ)] Zt' = (pc.Zt : ℝ) := by
      simp only [Zt']; rw [ev_Za 1 _ e1 _ 0 (by norm_num)]; simp only [Zt, List.getD_cons_zero]; push_cast; ring
    have h3 : (pc.MZ n i j a b : ℝ) = resAbs (R := ℝ) n i j a b (ev [1] rNt) (ev [1] rDt) (ev [1] cDt)
        (fun i j a b => ev [1] (Pt i j a b)) := by
      rw [MZ, h2]
      congr 1
      · simp only [rNt]; split_ifs <;> simp [eU, eZ]
      · simp only [rDt]; split_ifs <;> simp [eU, eZ]
      · simp only [cDt, ev_mul, ev_ofInt, ev_rpow, eZ]; push_cast [rpow_int]; ring
      · funext i j a b
        simp only [Pt, ev_homd, eU, eZ]
        have := ev_homd (R := ℤ) [] pc.Ut pc.Zt 3 (pc.rawA i j a b)
        simpa using this
    rw [← h3] at h1
    exact_mod_cast h1
  have hM0 : 0 ≤ pc.MZ n i j a b := by rw [← hMeq]; exact evZ_nonneg 1 Gt _ hGt0 (by simp)
  have hleafM : Leaves (fun c => |c| ≤ pc.MZ n i j a b) 1 G := by
    have := leaf_le_total 1 Gt hGt0
    simp only [List.replicate_one] at this
    rw [hMeq] at this
    exact dom_leaves 1 G Gt _ hdom this
  have hB2 : 2 ≤ 2 ^ pc.w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ pc.w := Nat.pow_le_pow_right (by norm_num) hw
  have hleaf : Leaves (fun c => 2 * |c| < ((2 ^ pc.w : ℕ) : ℤ)) 1 G :=
    leaves_mono _ _ 1 G hleafM (fun z hz => by push_cast; linarith)
  have eB : ((pts (2 ^ pc.w) [4]) : List ℤ) = [pc.BB] := by simp [pts, Lp, BB]
  have hKeq : evZ 1 (pts (2 ^ pc.w) [4]) G = ((pc.KZ n i j a b).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hK0, eB]
    have hl : ([(pc.BB : ℝ)] : List ℝ).length = 1 := rfl
    have h1 := evZ_cast 1 [pc.BB] G
    simp only [List.map_cons, List.map_nil] at h1
    rw [hG, ev_resGH_map] at h1
    have h2 := ev_resGH_map (R := ℤ) [] n i j a b (if pc.inf then pc.ZZ else pc.UZ) (if pc.inf then pc.UZ else pc.ZZ)
      (pc.L * rpow pc.ZZ 3) (fun i j a b => homd pc.UZ pc.ZZ 3 (pc.raw i j a b))
    simp only [ev_intE] at h2
    have eU : ev [(pc.BB : ℝ)] Ua = (pc.UZ : ℝ) := by
      simp only [Ua]; rw [ev_Ua 1 _ hl _ _ 0 (by norm_num)]; simp [UZ]
    have eZ : ev [(pc.BB : ℝ)] Za = (pc.ZZ : ℝ) := by
      simp only [Za]; rw [ev_Za 1 _ hl _ 0 (by norm_num)]; simp [ZZ]
    have h3 : (pc.KZ n i j a b : ℝ) = resGH (R := ℝ) n i j a b (ev [(pc.BB : ℝ)] rNa)
        (ev [(pc.BB : ℝ)] rDa) (ev [(pc.BB : ℝ)] cDa)
        (fun i j a b => ev [(pc.BB : ℝ)] (Pa i j a b)) := by
      rw [KZ, h2]
      congr 1
      · simp only [rNa]; split_ifs <;> simp [eU, eZ]
      · simp only [rDa]; split_ifs <;> simp [eU, eZ]
      · simp only [cDa, ev_mul, ev_ofInt, ev_rpow, eZ]; push_cast [rpow_int]; ring
      · funext i j a b
        simp only [Pa, ev_homd, eU, eZ]
        have := ev_homd (R := ℤ) [] pc.UZ pc.ZZ 3 (pc.raw i j a b)
        simpa using this
    rw [← h3] at h1
    exact_mod_cast h1
  have hSD := smallDigits_sound hw 4 _ 5 hsd
  have hpos : Leaves (fun c => 0 ≤ c) 1 G :=
    kron_nonneg hB2 1 [4] G _ rfl hshape hleaf hKeq (by simpa [Lp] using hSD)
  -- the real point
  have hb0 : (0 : ℝ) < pc.bx.b := by
    have : (pc.bx.a : ℝ) < pc.bx.b := by exact_mod_cast hab
    have : (0 : ℝ) ≤ pc.bx.a := by exact_mod_cast ha
    linarith
  have h1' : (pc.bx.a : ℝ) ≤ pc.bx.q * x := by rw [div_le_iff₀ hq'] at hx1; linarith
  have h2' : pc.bx.q * x < (pc.bx.b : ℝ) := by rw [lt_div_iff₀ hq'] at hx2; linarith
  set y := (pc.bx.q * x - pc.bx.a) / (pc.bx.b - pc.bx.q * x) with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hyU : (pc.bx.a : ℝ) + pc.bx.b * y = pc.bx.q * (1 + y) * x := by
    have hne : (pc.bx.b : ℝ) - pc.bx.q * x ≠ 0 := (sub_pos.mpr h2').ne'
    rw [hy]; field_simp; ring
  have hZy : (0 : ℝ) < pc.bx.q * (1 + y) := by positivity
  have hev := ev_nonneg_leaves 1 G [y] hpos (by simpa using hy0)
  have e1y : ([y] : List ℝ).length = 1 := rfl
  have eUy : ev [y] Ua = pc.bx.q * (1 + y) * x := by
    simp only [Ua]; rw [ev_Ua 1 _ e1y _ _ 0 (by norm_num)]; simpa using hyU
  have eZy : ev [y] Za = pc.bx.q * (1 + y) := by
    simp only [Za]; rw [ev_Za 1 _ e1y _ 0 (by norm_num)]; simp
  set Zy := (pc.bx.q : ℝ) * (1 + y)
  have hrDy : ev [y] rDa ≠ 0 := by
    simp only [rDa]; split_ifs with h
    · rw [eUy]; have := hxp h; positivity
    · rw [eZy]; exact hZy.ne'
  rw [hG, ev_resGH [y] n i j a b _ _ _ _ ((pc.L : ℝ) * Zy ^ 3) (pc.Pcx x) (fun i j a b => by
      simp only [Pa, ev_homd, eUy, eZy]
      rw [homd_real _ _ hZy.ne' 3 _ (by have := hlen i j a b; omega)]
      rw [show Zy * x / Zy = x by field_simp]
      simp only [Pcx]; field_simp)
    (by simp only [cDa, ev_mul, ev_ofInt, ev_rpow, eZy]) hrDy] at hev
  have hratio : ev [y] rNa / ev [y] rDa = (if pc.inf then x⁻¹ else x) := by
    simp only [rNa, rDa]; split_ifs with h
    · rw [eUy, eZy]; have := hxp h; field_simp
    · rw [eUy, eZy]; field_simp
  rw [hratio] at hev
  have hrDpos : 0 < ev [y] rDa := by
    simp only [rDa]; split_ifs with h
    · rw [eUy]; have := hxp h; positivity
    · rw [eZy]; exact hZy
  have hRC : 0 ≤ resChain n (if pc.inf then x⁻¹ else x) (pc.Pcx x) i j a b := by
    have hc : 0 < (pc.L : ℝ) * Zy ^ 3 * ev [y] rDa := by positivity
    exact (mul_nonneg_iff_of_pos_left hc).mp hev
  rw [ev_tree pc n i j a b x hL'.ne' (fun h => (hxp h).ne')]
  have : 0 ≤ (pc.L : ℝ) * (if pc.inf then x else 1) := by
    split_ifs with h
    · have := hxp h; positivity
    · simpa using hL'.le
  exact mul_nonneg this hRC


theorem state_closed (hg : Good pc) (n i j a b : ℕ) (hst : pc.stOK n i j a b = true) (x : ℝ)
    (hx1 : (pc.bx.a : ℝ) / pc.bx.q ≤ x) (hx2 : x ≤ (pc.bx.b : ℝ) / pc.bx.q) (hxp : pc.inf → 0 < x) :
    0 ≤ ev [x] (pc.tree n i j a b) := by
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · exact pc.state_halfopen hg n i j a b hst x hx1 hlt hxp
  · -- endpoint: approach from the middle of the box
    have hq' : (0 : ℝ) < pc.bx.q := by exact_mod_cast hg.hq
    have hab' : (pc.bx.a : ℝ) / pc.bx.q < (pc.bx.b : ℝ) / pc.bx.q := by
      apply div_lt_div_of_pos_right _ hq'; exact_mod_cast hg.hab
    have ha0 : (0 : ℝ) ≤ (pc.bx.a : ℝ) / pc.bx.q := div_nonneg (by exact_mod_cast hg.ha) hq'.le
    set lo := (pc.bx.a : ℝ) / pc.bx.q
    set hi := (pc.bx.b : ℝ) / pc.bx.q
    set mid := (lo + hi) / 2
    let α : ℕ → ℝ := fun i => ([hi] : List ℝ).getD i 0
    let β : ℕ → ℝ := fun i => ([mid - hi] : List ℝ).getD i 0
    obtain ⟨L, hL, hLip⟩ := eval_affine α β (pc.tree n i j a b)
    have hpt : ∀ t : ℝ, (fun i => α i + t * β i) = fun i => ([hi + t * (mid - hi)] : List ℝ).getD i 0 := by
      intro t; funext k; rcases k with _ | k <;> simp [α, β]
    have key := nonneg_at_zero (fun t => (pc.tree n i j a b).eval (fun i => α i + t * β i)) L hL
      (fun t ht ht1 => by
        have : (fun i => α i + 0 * β i) = α := by funext k; ring
        simp only [this]; exact hLip t ht ht1)
      (fun t ht ht1 => by
        simp only [hpt]
        have hd : 0 < hi - lo := by linarith
        have e : hi + t * (mid - hi) = hi - t * (hi - lo) / 2 := by simp only [mid]; ring
        have p1 : 0 < t * (hi - lo) := mul_pos ht hd
        have p2 : t * (hi - lo) ≤ hi - lo := by nlinarith
        have := pc.state_halfopen hg n i j a b hst (hi + t * (mid - hi)) (by rw [e]; linarith) (by rw [e]; linarith)
          (fun _ => by rw [e]; linarith)
        exact this)
    have h0 : (fun i => α i + 0 * β i) = fun i => ([x] : List ℝ).getD i 0 := by
      funext k; rcases k with _ | k <;> simp [α, β, heq]
    simp only [h0] at key
    exact key

end PieceF

/-! ### pieces and coverage -/

def InPieceF (pc : PieceF) (r : ℝ) : Prop :=
  (pc.bx.a : ℝ) / pc.bx.q ≤ (if pc.inf then r⁻¹ else r) ∧ (if pc.inf then r⁻¹ else r) ≤ (pc.bx.b : ℝ) / pc.bx.q

lemma coverF_sound : ∀ (ps : List PieceF) (num den : ℤ), chkCoverF ps num den = true → 0 < den →
    ∀ r : ℝ, (num : ℝ) / den ≤ r → ∃ pc ∈ ps, InPieceF pc r
  | [], _, _, h, _, _, _ => by simp [chkCoverF] at h
  | pc :: ps, num, den, h, hden, r, hr => by
    unfold chkCoverF at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, h⟩ := h
    have hq' : (0 : ℝ) < pc.bx.q := by exact_mod_cast hq
    have hd : (0 : ℝ) < den := by exact_mod_cast hden
    by_cases hinf : pc.inf
    · simp only [hinf, if_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨_, ha⟩, hb⟩, hnum⟩ := h
      refine ⟨pc, by simp, ?_⟩
      simp only [InPieceF, hinf, if_true]
      have hn : (0 : ℝ) < num := by exact_mod_cast hnum
      have hr0 : 0 < r := lt_of_lt_of_le (div_pos hn hd) hr
      have hb' : (pc.bx.q : ℝ) * den ≤ pc.bx.b * num := by exact_mod_cast hb
      rw [ha]; simp only [Int.cast_zero, zero_div]
      refine ⟨inv_nonneg.mpr hr0.le, ?_⟩
      have h1 : (num : ℝ) ≤ r * den := (div_le_iff₀ hd).mp hr
      have h2 : (pc.bx.q : ℝ) * num ≤ (r * pc.bx.b) * num := by
        have := mul_le_mul_of_nonneg_left h1 hq'.le
        have h3 : r * ((pc.bx.q : ℝ) * den) ≤ r * (pc.bx.b * num) := mul_le_mul_of_nonneg_left hb' hr0.le
        nlinarith
      have h4 := le_of_mul_le_mul_right h2 hn
      rw [le_div_iff₀ hq', inv_mul_le_iff₀ hr0]
      linarith
    · simp only [hinf, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, hc⟩ := h
      have ha' : (pc.bx.a : ℝ) / pc.bx.q ≤ num / den := by
        rw [div_le_div_iff₀ hq' hd]; exact_mod_cast ha
      by_cases hrb : r ≤ (pc.bx.b : ℝ) / pc.bx.q
      · refine ⟨pc, by simp, ?_⟩
        simp only [InPieceF, hinf, Bool.false_eq_true, if_false]
        exact ⟨le_trans ha' hr, hrb⟩
      · obtain ⟨pc', hm, hp⟩ := coverF_sound ps pc.bx.b pc.bx.q hc hq r (by linarith [not_le.mp hrb])
        exact ⟨pc', by simp [hm], hp⟩

set_option maxHeartbeats 4000000 in
theorem pieceF_sound (n : ℕ) (hn : 2 ≤ n) (pc : PieceF) (h : pc.chk n = true) (r : ℝ) (hr : 1 < r)
    (hin : InPieceF pc r) :
    let v := if pc.inf then r⁻¹ else r
    pc.Pcx v 0 0 0 0 = 0 ∧ 0 ≤ pc.Pcx v n n 1 1 ∧
    (∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
      ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1) → 0 ≤ resChain n r (pc.Pcx v) i j a b) ∧
    (n : ℝ) * (pc.Pcx v 1 0 0 0 + pc.Pcx v 0 1 0 0) + pc.Pcx v 0 0 1 0 + pc.Pcx v 0 0 0 1 < 0 := by
  intro v
  unfold PieceF.chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hdQ⟩, hq⟩, ha⟩, hab⟩, hw⟩, hlenT⟩, hext⟩, hfix⟩, hbc⟩, hbz1⟩, hbz2⟩, hQp⟩, hres⟩ := h
  have hL' : (0 : ℝ) < pc.L := by exact_mod_cast hL
  have hr0 : 0 < r := by linarith
  have hv : 0 < v := by simp only [v]; split_ifs <;> positivity
  have hlen : ∀ i j a b, (pc.raw i j a b).length ≤ 4 := by
    intro i j a b
    have key : ∀ i j a b, (pc.rawF i j a b).length ≤ 4 := by
      intro i j a b
      have hs : (pc.slc i j a b).length ≤ 3 := le_trans (List.length_take_le _ _) hlenT
      unfold PieceF.rawF
      split_ifs <;> first | omega | (simp only [List.length_cons]; omega)
    unfold PieceF.raw; split_ifs <;> exact key _ _ _ _
  have hg : PieceF.Good pc := ⟨hL, hq, ha, hab, hw, hlen⟩
  have hB : InBox [pc.bx] [v] := by simp only [InBox]; exact ⟨hin, trivial⟩
  have hsym : ∀ i j a b, pc.Pcx v i j a b = pc.Pcx v j i b a := by
    intro i j a b; simp only [PieceF.Pcx, pc.raw_symm i j a b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [PieceF.Pcx]; rw [hor_nil_list v _ hext]; simp
  · have h2 := kcheck_ev hfix rfl hB
    simp only [PieceF.Pf, le_refl, Nat.le_succ, and_self, if_true, show (1 : ℕ) ≤ 1 from le_rfl] at h2
    rw [ev_ex1_0] at h2
    exact div_nonneg h2 hL'.le
  · -- residuals
    have canon : ∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
        ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1) →
        (i < j ∨ (i = j ∧ a ≤ b)) → 0 ≤ resChain n r (pc.Pcx v) i j a b := by
      intro i j a b hi hj ha' hb' h0 h1 hc
      have hm := hres _ (mem_transient hi hj ha' hb' h0 h1)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hm
      rcases hm with hm | hm
      · exact absurd hc hm
      · have hT := pc.state_closed hg n i j a b hm v hin.1 hin.2 (fun _ => hv)
        rw [PieceF.ev_tree pc n i j a b v hL'.ne' (fun _ => hv.ne')] at hT
        have hrr : (if pc.inf then v⁻¹ else v) = r := by simp only [v]; split_ifs <;> simp
        rw [hrr] at hT
        have hpos : 0 < (pc.L : ℝ) * (if pc.inf then v else 1) := by split_ifs <;> positivity
        exact (mul_nonneg_iff_of_pos_left hpos).mp hT
    intro i j a b hi hj ha' hb' h0 h1
    by_cases hc : i < j ∨ (i = j ∧ a ≤ b)
    · exact canon i j a b hi hj ha' hb' h0 h1 hc
    · rw [← resChain_swap n r (pc.Pcx v) hsym i j a b]
      exact canon j i b a hj hi hb' ha' (by tauto) (by tauto) (by omega)
  · have hz1 := kcheck_ev hbz1 rfl hB
    have hz2 := kcheck_ev hbz2 rfl hB
    simp only [ev_negE] at hz2
    have hz : ev [v] (pc.bz n) = 0 := by linarith
    have hq1 := kcheck_ev hQp rfl hB
    simp only [ev_exs, ev_mulE, ev_c, Int.cast_one, ev_ex1_0] at hq1
    have hdQ' : (0 : ℝ) < pc.dQ := by exact_mod_cast hdQ
    have hQ : 0 < hor v [] pc.bQ := by
      by_contra hc; push_neg at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos hdQ'.le hc]
    have hF : 0 < ev [v] (rpow (Ex.add (Ex.c (-pc.bc)) (Ex.v 0)) pc.bk) := by
      rw [ev_ex]
      have r1 : ∀ k, (rpow (Ex.add (Ex.c (-pc.bc)) (Ex.v 0)) k).eval (fun i => ([v] : List ℝ).getD i 0) =
          (-(pc.bc : ℝ) + v) ^ k := by
        intro k; induction k with
        | zero => simp only [rpow, pow_zero]; show ((1:ℤ):ℝ) = 1; simp
        | succ k ih => simp only [rpow] at ih ⊢; show _ * _ = _; rw [ih]; simp [Ex.eval, pow_succ]
      rw [r1]
      rcases hbc with h0 | h0
      · rw [h0]; simp
      · apply pow_pos
        simp only [v] at hv ⊢
        split_ifs at h0 hv ⊢ with hi
        · have : (pc.bc : ℝ) ≤ 0 := by exact_mod_cast h0
          linarith
        · have : (pc.bc : ℝ) ≤ 1 := by exact_mod_cast h0
          linarith
    simp only [PieceF.bz, PieceF.bnd, ev_addE, ev_mulE, ev_c, ev_ex1_0] at hz
    have hPf : ∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 → ev [v] (pc.Pf n i j a b) = hor v [] (pc.raw i j a b) := by
      intro i j a b hi hj ha hb; simp only [PieceF.Pf, hi, hj, ha, hb, and_self, if_true, ev_ex1_0]
    rw [hPf 1 0 0 0 (by omega) (by omega) (by omega) (by omega), hPf 0 1 0 0 (by omega) (by omega) (by omega) (by omega),
      hPf 0 0 1 0 (by omega) (by omega) (by omega) (by omega), hPf 0 0 0 1 (by omega) (by omega) (by omega) (by omega)] at hz
    have key : (n : ℝ) * (hor v [] (pc.raw 1 0 0 0) + hor v [] (pc.raw 0 1 0 0)) + hor v [] (pc.raw 0 0 1 0) +
        hor v [] (pc.raw 0 0 0 1) < 0 := by push_cast at hz; nlinarith [mul_pos hF hQ]
    simp only [PieceF.Pcx]
    have e : ∀ X1 X2 X3 X4 L : ℝ, (n : ℝ) * (X1 / L + X2 / L) + X3 / L + X4 / L = ((n : ℝ) * (X1 + X2) + X3 + X4) / L := by
      intros; ring
    rw [e]
    exact div_neg_of_neg_of_pos key hL'

theorem suppress_of_chkNF (n : ℕ) (ps : List PieceF) (h : chkNF n ps = true) (r : ℝ) (hr : 1 < r)
    {x : Finset (LV n) → ℝ} (hx : (G n).IsFixation r x) :
    (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  unfold chkNF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hcov⟩, hall⟩ := h
  obtain ⟨pc, hpc, hin⟩ := coverF_sound ps 1 1 hcov one_pos r (by simp; exact hr.le)
  obtain ⟨h0, h1, hres, hneg⟩ := pieceF_sound n hn pc (hall pc hpc) r hr hin
  set Pc := pc.Pcx (if pc.inf then r⁻¹ else r)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                         linarith
  apply suppression_of_lumped_cert hn hr hx (fun a b c d => ((n : ℝ) - 1) * Pc a b c d)
  · simp only [Pc] at h0 ⊢; rw [h0]; ring
  · exact mul_nonneg hn1.le h1
  · intro cA cB hA hB hcA hcB hhA hhB h0' h1'
    exact lumped_of_resChain hn (by linarith) Pc cA cB hA hB hcA hcB hhA hhB (hres cA cB hA hB hcA hcB hhA hhB h0' h1')
  · have := mul_neg_of_pos_of_neg hn1 hneg
    linarith


end PC
end

