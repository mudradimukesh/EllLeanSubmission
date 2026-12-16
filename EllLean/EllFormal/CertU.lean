import EllFormal.ResPoly

/-!
# Uniform certificates (all `n ≥ 30`)

A family certificate gives the 13 parameters of the quadratic ansatz as `θ_k = N_k / Dn`, where `N_k, Dn`
are polynomials in two parameters `(p₁, p₂)` ranging over a box.  The parameters encode `(n, r)`:

* kind 0 (bulk):   `p₁ = r - ra`, `p₂ = e = 1/n`;
* kind 1 (window): `p₁ = σ = (r-1) n`, `p₂ = e`;
* kind 2 (mid):    `p₁ = t = r - 1`, `p₂ = ρ = e / t`;
* kind 3 (tail):   `p₁ = s = 1/r`, `p₂ = e`.

The residual at every lattice point `(i,j)` is controlled by finitely many polynomial positivity tests in
four variables `(u₁, u₂, p₁, p₂)`: the corner points `i, j < 4` are tested individually and the remaining
points through boxes in `x = i/n`, `y = j/n` (written via `u₁, u₂ ∈ [0,1]`).
-/

open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false

namespace PC
open Coef

abbrev R2 := List (List ℚ)
abbrev R4 := List (List R2)

def oneR {R : Type} [Coef R] : R := ofInt 1
def c4 (p : R2) : R4 := [[p]]
def u1 : R4 := [zero, oneR]
def u2 : R4 := [[zero, oneR]]
def v1 : R2 := [zero, oneR]
def v2 : R2 := [[0, 1]]
def cQ (q : ℚ) : R2 := [[q]]
def nQ {R : Type} [Coef R] (k : ℕ) : R := ofInt (k : ℤ)

structure FamU where
  kind : ℕ
  ra : ℚ
  B1 : Bx
  B2 : Bx
  n0 : ℕ
  mode : ℕ
  N : Array R2
  Dn : R2
  k1 : ℕ
  k2 : ℕ
  Q : R2
deriving Inhabited

namespace FamU
variable (F : FamU)

def E : R2 := if F.kind = 2 then mul v1 v2 else v2
def rN : R2 :=
  if F.kind = 0 then add (cQ F.ra) v1 else if F.kind = 1 then add oneR (mul v1 v2)
  else if F.kind = 2 then add oneR v1 else oneR
def rD : R2 := if F.kind = 3 then v1 else oneR
def th (k : ℕ) : R2 := F.N.getD k []

def E4 : R4 := c4 F.E
def Q4 (X Y : R4) (a b : ℕ) : R4 := quadPH (fun k => c4 (F.th k)) X Y oneR a b
def B4 : List Bx := [⟨0, 1, 1, 0⟩, ⟨0, 1, 1, 0⟩, F.B1, F.B2]

/-- `K e + (1 - K e) u` -/
def side (u : R4) : R4 := add (mul (nQ 4) F.E4) (mul (sub oneR (mul (nQ 4) F.E4)) u)
def pt (i : ℕ) : R4 := mul (nQ i) F.E4

def resAt (X Y : R4) (a b : ℕ) : Bool :=
  boxnnA F.B4 (resUH X Y F.E4 (c4 F.rN) (c4 F.rD) (c4 F.Dn) a b F.Q4)

def chkInner (a b : ℕ) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    (i == 0 && j == 0 && a == 0 && b == 0) || F.resAt (F.pt i) (F.pt j) a b

def chkOuter (a b : ℕ) : Bool :=
  if F.mode = 0 then F.resAt (F.side u1) u2 a b && F.resAt u1 (F.side u2) a b
  else ((List.range 4).all fun i => F.resAt (F.pt i) (F.side u2) a b && F.resAt (F.side u1) (F.pt i) a b)
    && F.resAt (F.side u1) (F.side u2) a b

def bnd : R2 :=
  let th := F.th
  add (add (quadPH th F.E zero oneR 0 0) (quadPH th zero F.E oneR 0 0))
    (mul F.E (add (quadPH th zero zero oneR 1 0) (quadPH th zero zero oneR 0 1)))

def mono : R2 := mul (ppow v1 F.k1) (ppow v2 F.k2)

def chk : Bool :=
  boxposA [F.B1, F.B2] F.Dn &&
  boxnnA [F.B1, F.B2] (quadPH F.th oneR oneR oneR 1 1) &&
  isZ (add F.bnd (mul F.mono F.Q)) && boxposA [F.B1, F.B2] F.Q &&
  ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (ℕ × ℕ)).all fun ab => F.chkInner ab.1 ab.2 && F.chkOuter ab.1 ab.2

end FamU
end PC

/-! ## Soundness of the uniform checker -/

namespace PC
open Coef

lemma ev_list {R : Type} [Coef R] (xs : List ℝ) (p : List R) : ev xs p = hor (xs.headD 0) xs.tail p := rfl

lemma inBox_zip : ∀ (Bs : List Bx) (ds : List ℕ) (xs : List ℝ), ds.length ≥ Bs.length → InBox Bs xs →
    InBox (List.zipWith (fun (B : Bx) d => { B with d := d }) Bs ds) xs
  | [], _, _, _, _ => by simp [InBox]
  | _ :: _, [], _, h, _ => by simp at h
  | B :: Bs, d :: ds, [], _, h => by simp [InBox] at h
  | B :: Bs, d :: ds, x :: xs, hl, h => by
    simp only [List.zipWith_cons_cons, InBox] at h ⊢
    exact ⟨h.1, inBox_zip Bs ds xs (by simp at hl; omega) h.2⟩

lemma boxnnA_ev {R : Type} [Coef R] (Bs : List Bx) (xs : List ℝ) (p : List R) (h : boxnnA Bs p = true)
    (hB : InBox Bs xs) : 0 ≤ ev xs p :=
  boxnn_ev _ xs p h (inBox_zip Bs _ xs (by simp) hB)

lemma boxposA_ev {R : Type} [Coef R] (Bs : List Bx) (xs : List ℝ) (p : List R) (h : boxposA Bs p = true)
    (hB : InBox Bs xs) : 0 < ev xs p :=
  boxpos_ev _ xs p h (inBox_zip Bs _ xs (by simp) hB)

@[simp] lemma ev_qq (xs : List ℝ) (z : ℚ) : ev xs z = (z : ℝ) := rfl

section evs
variable (w1 w2 p1 p2 : ℝ)
@[simp] lemma ev_c4 (p : R2) : ev [w1, w2, p1, p2] (c4 p) = ev [p1, p2] p := by
  simp [c4, ev_list]
@[simp] lemma ev_u1 : ev [w1, w2, p1, p2] u1 = w1 := by simp [u1, ev_list, oneR]
@[simp] lemma ev_u2 : ev [w1, w2, p1, p2] u2 = w2 := by simp [u2, ev_list, oneR]
@[simp] lemma ev_v1 : ev [p1, p2] v1 = p1 := by simp [v1, ev_list, oneR]
@[simp] lemma ev_v2 : ev [p1, p2] v2 = p2 := by simp [v2, ev_list]
@[simp] lemma ev_cQ (q : ℚ) : ev [p1, p2] (cQ q) = q := by simp [cQ, ev_list]
@[simp] lemma ev_oneR {R : Type} [Coef R] (xs : List ℝ) : ev xs (oneR : R) = 1 := by simp [oneR]
@[simp] lemma ev_nQ {R : Type} [Coef R] (xs : List ℝ) (k : ℕ) : ev xs (nQ k : R) = k := by simp [nQ]
end evs

namespace FamU
variable (F : FamU)

/-- the ansatz parameters at a parameter point -/
noncomputable def θv (p1 p2 : ℝ) (k : ℕ) : ℝ := ev [p1, p2] (F.th k) / ev [p1, p2] F.Dn

lemma th_eq (p1 p2 : ℝ) (hD : 0 < ev [p1, p2] F.Dn) :
    (fun k => ev [p1, p2] (F.th k)) = fun k => ev [p1, p2] F.Dn * F.θv p1 p2 k := by
  funext k; simp only [θv]; field_simp

lemma resAt_sound {X Y : R4} {a b : ℕ} (h : F.resAt X Y a b = true) {w1 w2 p1 p2 : ℝ}
    (hB : InBox F.B4 [w1, w2, p1, p2]) {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n) (ha : a ≤ 1) (hb : b ≤ 1)
    (hX : ev [w1, w2, p1, p2] X = (i : ℝ) / n) (hY : ev [w1, w2, p1, p2] Y = (j : ℝ) / n)
    (hE : ev [p1, p2] F.E = 1 / n) (hD : 0 < ev [p1, p2] F.Dn) (hrD : 0 < ev [p1, p2] F.rD) :
    0 ≤ resChain n (ev [p1, p2] F.rN / ev [p1, p2] F.rD)
      (fun i j a b => quadR (F.θv p1 p2) ((i : ℝ) / n) ((j : ℝ) / n) 1 a b) i j a b := by
  have h0 := boxnnA_ev _ _ _ h hB
  have hQ : ∀ X' Y' a' b', ev [w1, w2, p1, p2] (F.Q4 X' Y' a' b') =
      ev [p1, p2] F.Dn * quadR (F.θv p1 p2) (ev [w1, w2, p1, p2] X') (ev [w1, w2, p1, p2] Y') 1 a' b' := by
    intro X' Y' a' b'
    simp only [Q4, ev_quadPH, ev_c4, ev_oneR]
    rw [th_eq F p1 p2 hD, quadR_scale]
  rw [ev_resUH _ _ _ _ _ _ _ _ _ _ (fun x y a b => ev [p1, p2] F.Dn * quadR (F.θv p1 p2) x y 1 a b) hQ] at h0
  simp only [E4, ev_c4, hX, hY, hE] at h0
  rw [resUR_chain n i j a b hn hi hj ha hb _ _ _ hrD.ne'] at h0
  have hpos : 0 < ev [p1, p2] F.Dn * ev [p1, p2] F.rD * (1 / (n : ℝ)) ^ 3 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact (mul_nonneg_iff_of_pos_left hpos).mp h0


noncomputable def Pcf (n : ℕ) (p1 p2 : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ :=
  fun i j a b => quadR (F.θv p1 p2) ((i : ℝ) / n) ((j : ℝ) / n) 1 a b

lemma ev_pt (w1 w2 p1 p2 : ℝ) (i : ℕ) : ev [w1, w2, p1, p2] (F.pt i) = i * ev [p1, p2] F.E := by
  simp [pt, E4]

lemma ev_side (w1 w2 p1 p2 : ℝ) (u : R4) :
    ev [w1, w2, p1, p2] (F.side u) = 4 * ev [p1, p2] F.E + (1 - 4 * ev [p1, p2] F.E) * ev [w1, w2, p1, p2] u := by
  simp [side, E4]

lemma B4_in {w1 w2 p1 p2 : ℝ} (hB : InBox [F.B1, F.B2] [p1, p2]) (h1 : 0 ≤ w1) (h1' : w1 ≤ 1)
    (h2 : 0 ≤ w2) (h2' : w2 ≤ 1) : InBox F.B4 [w1, w2, p1, p2] := by
  simp only [B4, InBox] at hB ⊢
  norm_num
  exact ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, hB.1, hB.2.1⟩

lemma side_pt {n i : ℕ} (hn : 5 ≤ n) (hi : 4 ≤ i) (hin : i ≤ n) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ 4 * (1 / (n : ℝ)) + (1 - 4 * (1 / (n : ℝ))) * w = (i : ℝ) / n := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hi' : (4 : ℝ) ≤ i := by exact_mod_cast hi
  have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
  refine ⟨((i : ℝ) - 4) / ((n : ℝ) - 4), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_le_one (by linarith)]; linarith
  · have : (n : ℝ) - 4 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp; ring

theorem fam_sound (h : F.chk = true) {p1 p2 : ℝ} (hB : InBox [F.B1, F.B2] [p1, p2]) {n : ℕ} (hn : 5 ≤ n)
    (hE : ev [p1, p2] F.E = 1 / n) (hrD : 0 < ev [p1, p2] F.rD)
    (hk1 : F.k1 = 0 ∨ 0 < p1) (hk2 : F.k2 = 0 ∨ 0 < p2) :
    F.Pcf n p1 p2 0 0 0 0 = 0 ∧ 0 ≤ F.Pcf n p1 p2 n n 1 1 ∧
    (∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
      ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1) →
      0 ≤ resChain n (ev [p1, p2] F.rN / ev [p1, p2] F.rD) (F.Pcf n p1 p2) i j a b) ∧
    (n : ℝ) * (F.Pcf n p1 p2 1 0 0 0 + F.Pcf n p1 p2 0 1 0 0) + F.Pcf n p1 p2 0 0 1 0 + F.Pcf n p1 p2 0 0 0 1 < 0 := by
  unfold chk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hDn, hfix⟩, hbz⟩, hQp⟩, hres⟩ := h
  have hD := boxposA_ev _ _ _ hDn hB
  have hn0 : (0 : ℝ) < n := by have : (5 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hthe := th_eq F p1 p2 hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Pcf, quadR]
  · have h2 := boxnnA_ev _ _ _ hfix hB
    simp only [ev_quadPH, ev_oneR, hthe, quadR_scale] at h2
    have h3 : 0 ≤ quadR (F.θv p1 p2) 1 1 1 1 1 := (mul_nonneg_iff_of_pos_left hD).mp h2
    simp only [Pcf, div_self hn0.ne']; exact h3
  · intro i j a b hi hj ha hb h0 h1
    have hab := hres (a, b) (by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp)
    obtain ⟨hin, hout⟩ := hab
    simp only at hin hout
    unfold chkInner at hin
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hin
    have pt_val : ∀ k : ℕ, ∀ w1 w2 : ℝ, ev [w1, w2, p1, p2] (F.pt k) = (k : ℝ) / n := by
      intro k w1 w2; rw [ev_pt, hE]; ring
    have sideE : ∀ w1 w2 : ℝ, ∀ u : R4, ev [w1, w2, p1, p2] (F.side u) =
        4 * (1 / (n : ℝ)) + (1 - 4 * (1 / (n : ℝ))) * ev [w1, w2, p1, p2] u := by
      intro w1 w2 u; rw [ev_side, hE]
    have hjn : (0 : ℝ) ≤ (j : ℝ) / n ∧ (j : ℝ) / n ≤ 1 := ⟨by positivity, by
      rw [div_le_one hn0]; exact_mod_cast hj⟩
    have hin' : (0 : ℝ) ≤ (i : ℝ) / n ∧ (i : ℝ) / n ≤ 1 := ⟨by positivity, by
      rw [div_le_one hn0]; exact_mod_cast hi⟩
    have go := fun {X Y : R4} (hc : F.resAt X Y a b = true) {w1 w2 : ℝ} (h1 : 0 ≤ w1) (h1' : w1 ≤ 1)
        (h2 : 0 ≤ w2) (h2' : w2 ≤ 1) (hX : ev [w1, w2, p1, p2] X = (i : ℝ) / n)
        (hY : ev [w1, w2, p1, p2] Y = (j : ℝ) / n) =>
      F.resAt_sound hc (F.B4_in hB h1 h1' h2 h2') (by omega) hi hj ha hb hX hY hE hD hrD
    by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4
    · rcases hin i hi4 j hj4 with hz | hc
      · exact absurd ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩ h0
      · exact go hc le_rfl zero_le_one le_rfl zero_le_one (pt_val _ _ _) (pt_val _ _ _)
    all_goals
      unfold chkOuter at hout
      split_ifs at hout with hmode
    · -- mode 0, i < 4 ≤ j : box Y
      simp only [Bool.and_eq_true] at hout
      obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hj
      exact go hout.2 hin'.1 hin'.2 hw0 hw1 (by simp) (by rw [sideE]; simpa using hw)
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hout
      obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hj
      exact go (hout.1 i hi4).1 le_rfl zero_le_one hw0 hw1 (pt_val _ _ _) (by rw [sideE]; simpa using hw)
    · simp only [Bool.and_eq_true] at hout
      obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hi
      exact go hout.1 hw0 hw1 hjn.1 hjn.2 (by rw [sideE]; simpa using hw) (by simp)
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hout
      obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hi
      exact go (hout.1 j hj4).2 hw0 hw1 le_rfl zero_le_one (by rw [sideE]; simpa using hw) (pt_val _ _ _)
    · simp only [Bool.and_eq_true] at hout
      obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hi
      exact go hout.1 hw0 hw1 hjn.1 hjn.2 (by rw [sideE]; simpa using hw) (by simp)
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hout
      obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hi
      obtain ⟨w', hw0', hw1', hw'⟩ := side_pt hn (by omega) hj
      exact go hout.2 hw0 hw1 hw0' hw1' (by rw [sideE]; simpa using hw) (by rw [sideE]; simpa using hw')
  · have hz := isZ_ev [p1, p2] _ hbz
    have hq := boxposA_ev _ _ _ hQp hB
    have hm : 0 < ev [p1, p2] F.mono := by
      simp only [mono, ev_mul, ev_list, hor_ppow]
      simp only [List.headD_cons, List.tail_cons] at *
      have e1 : hor p1 [p2] v1 = p1 := ev_v1 p1 p2
      have e2 : hor p1 [p2] v2 = p2 := ev_v2 p1 p2
      rw [e1, e2]
      apply mul_pos
      · rcases hk1 with h | h
        · rw [h]; simp
        · positivity
      · rcases hk2 with h | h
        · rw [h]; simp
        · positivity
    simp only [ev_add, ev_mul] at hz
    simp only [bnd, ev_add, ev_mul, ev_quadPH, ev_oneR, ev_zero, hE, hthe, quadR_scale] at hz
    have key : ev [p1, p2] F.Dn * (quadR (F.θv p1 p2) (1 / n) 0 1 0 0 + quadR (F.θv p1 p2) 0 (1 / n) 1 0 0 +
        1 / n * (quadR (F.θv p1 p2) 0 0 1 1 0 + quadR (F.θv p1 p2) 0 0 1 0 1)) < 0 := by
      nlinarith [mul_pos hm hq]
    have key2 : quadR (F.θv p1 p2) (1 / n) 0 1 0 0 + quadR (F.θv p1 p2) 0 (1 / n) 1 0 0 +
        1 / n * (quadR (F.θv p1 p2) 0 0 1 1 0 + quadR (F.θv p1 p2) 0 0 1 0 1) < 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_nonneg hD.le hc]
    simp only [Pcf, Nat.cast_one, Nat.cast_zero, zero_div]
    have e : (n : ℝ) * (quadR (F.θv p1 p2) (1 / n) 0 1 0 0 + quadR (F.θv p1 p2) 0 (1 / n) 1 0 0) +
        quadR (F.θv p1 p2) 0 0 1 1 0 + quadR (F.θv p1 p2) 0 0 1 0 1 =
        n * (quadR (F.θv p1 p2) (1 / n) 0 1 0 0 + quadR (F.θv p1 p2) 0 (1 / n) 1 0 0 +
        1 / n * (quadR (F.θv p1 p2) 0 0 1 1 0 + quadR (F.θv p1 p2) 0 0 1 0 1)) := by
      field_simp
      ring
    rw [e]
    exact mul_neg_of_pos_of_neg hn0 key2
end FamU
end PC
