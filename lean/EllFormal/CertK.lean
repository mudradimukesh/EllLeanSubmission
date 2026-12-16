import EllFormal.ResPoly
import EllFormal.Eng

/-!
# Uniform certificates (all `n ≥ n₀`), checked with the Kronecker engine

Variables of the expression trees: `p₁ = x₀`, `p₂ = x₁` (family parameters), `u₁ = x₂`, `u₂ = x₃` (lattice boxes).
-/

open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false

noncomputable section
namespace PC
open Coef

def ex1 (i : ℕ) : List ℤ → Ex
  | [] => .c 0
  | a :: l => .add (.c a) (.mul (.v i) (ex1 i l))

def ex2 : List (List ℤ) → Ex
  | [] => .c 0
  | r :: l => .add (ex1 1 r) (.mul (.v 0) (ex2 l))

def exs (a b : Ex) : Ex := .add a (.neg b)

structure FamK where
  kind : ℕ
  raN : ℤ
  raD : ℤ
  B1 : Bx
  B2 : Bx
  mode : ℕ
  N : List (List (List ℤ))
  Dn : List (List ℤ)
  k1 : ℕ
  k2 : ℕ
  Q : List (List ℤ)
  dQ : ℤ

namespace FamK
variable (F : FamK)

def th (k : ℕ) : Ex := ex2 (F.N.getD k [])
def DnE : Ex := ex2 F.Dn
def QE : Ex := ex2 F.Q
def E : Ex := if F.kind = 2 then .mul (.v 0) (.v 1) else .v 1
def rN : Ex :=
  if F.kind = 0 then .add (.c F.raN) (.mul (.c F.raD) (.v 0)) else if F.kind = 1 then .add (.c 1) (.mul (.v 0) (.v 1))
  else if F.kind = 2 then .add (.c 1) (.v 0) else .c 1
def rD : Ex := if F.kind = 0 then .c F.raD else if F.kind = 3 then .v 0 else .c 1

def Q4 (X Y : Ex) (a b : ℕ) : Ex := quadPH F.th X Y (.c 1) a b
def B4 : List Bx := [F.B1, F.B2, ⟨0, 1, 1, 0⟩, ⟨0, 1, 1, 0⟩]
def side (u : Ex) : Ex := .add (.mul (.c 4) F.E) (.mul (exs (.c 1) (.mul (.c 4) F.E)) u)
def pt (i : ℕ) : Ex := .mul (.c i) F.E

def resAt (X Y : Ex) (a b : ℕ) : Bool := kcheck F.B4 (resUH X Y F.E F.rN F.rD F.DnE a b F.Q4)

/-- canonical states: `(a,b) = (1,0)`, or `a = b` and `j ≤ i` (the others follow by the `A ↔ B` symmetry) -/
def chkInner (a b : ℕ) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    (i == 0 && j == 0 && a == 0 && b == 0) || (a == b && decide (i < j)) || F.resAt (F.pt i) (F.pt j) a b

def chkOuter (a b : ℕ) : Bool :=
  if a = b then
    (if F.mode = 0 then F.resAt (F.side (.v 2)) (.v 3) a b
     else ((List.range 4).all fun j => F.resAt (F.side (.v 2)) (F.pt j) a b) && F.resAt (F.side (.v 2)) (F.side (.v 3)) a b)
  else
    (if F.mode = 0 then F.resAt (F.side (.v 2)) (.v 3) a b && F.resAt (.v 2) (F.side (.v 3)) a b
     else ((List.range 4).all fun i => F.resAt (F.pt i) (F.side (.v 3)) a b && F.resAt (F.side (.v 2)) (F.pt i) a b)
      && F.resAt (F.side (.v 2)) (F.side (.v 3)) a b)

def bnd : Ex :=
  .add (.add (quadPH F.th F.E (.c 0) (.c 1) 0 0) (quadPH F.th (.c 0) F.E (.c 1) 0 0))
    (.mul F.E (.add (quadPH F.th (.c 0) (.c 0) (.c 1) 1 0) (quadPH F.th (.c 0) (.c 0) (.c 1) 0 1)))

def mono : Ex := .mul (rpow (.v 0) F.k1) (rpow (.v 1) F.k2)
def bz : Ex := .add F.bnd (.mul F.mono F.QE)

/-- trees that must only involve `p₁, p₂` -/
def twoVar : List Ex := F.DnE :: F.QE :: F.E :: F.rN :: F.rD :: F.N.map ex2

def chk : Bool :=
  decide (0 < F.dQ) &&
  F.twoVar.all (fun T => decide (T.dg.length ≤ 2)) &&
  kcheck [F.B1, F.B2] (exs F.DnE (.c 1)) &&
  kcheck [F.B1, F.B2] (quadPH F.th (.c 1) (.c 1) (.c 1) 1 1) &&
  kcheck [F.B1, F.B2] F.bz && kcheck [F.B1, F.B2] (.neg F.bz) &&
  kcheck [F.B1, F.B2] (exs (.mul (.c F.dQ) F.QE) (.c 1)) &&
  ([(0, 0), (1, 0), (1, 1)] : List (ℕ × ℕ)).all fun ab => F.chkInner ab.1 ab.2 && F.chkOuter ab.1 ab.2


def chkPre : Bool :=
  decide (0 < F.dQ) &&
  F.twoVar.all (fun T => decide (T.dg.length ≤ 2)) &&
  kcheck [F.B1, F.B2] (exs F.DnE (.c 1)) &&
  kcheck [F.B1, F.B2] (quadPH F.th (.c 1) (.c 1) (.c 1) 1 1) &&
  kcheck [F.B1, F.B2] F.bz && kcheck [F.B1, F.B2] (.neg F.bz) &&
  kcheck [F.B1, F.B2] (exs (.mul (.c F.dQ) F.QE) (.c 1))

def chkReg (a b : ℕ) : Bool := F.chkInner a b && F.chkOuter a b

theorem chk_of_parts (h0 : F.chkPre = true) (h1 : F.chkReg 0 0 = true) (h2 : F.chkReg 1 0 = true)
    (h3 : F.chkReg 1 1 = true) : F.chk = true := by
  have e : F.chk = (F.chkPre && (F.chkReg 0 0 && (F.chkReg 1 0 && (F.chkReg 1 1 && true)))) := rfl
  rw [e, h0, h1, h2, h3]; rfl

end FamK

/-! ## Soundness -/

lemma quadR_swap (θ : ℕ → ℝ) (x y z : ℝ) (a b : ℕ) : quadR θ x y z a b = quadR θ y x z b a := by
  unfold quadR
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 <;> first | (exfalso; omega) | (exfalso; tauto) | ring

lemma ev_ex (xs : List ℝ) (e : Ex) : ev xs e = e.eval (fun i => xs.getD i 0) := rfl

lemma twovar_ev (T : Ex) (hT : T.dg.length ≤ 2) (p1 p2 w1 w2 : ℝ) :
    ev [p1, p2, w1, w2] T = ev [p1, p2] T := by
  rw [ev_ex, ev_ex]
  apply eval_congr
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> rfl

@[simp] lemma ev_exs (xs : List ℝ) (a b : Ex) : ev xs (exs a b) = ev xs a - ev xs b := by
  simp [exs, ev_ex, Ex.eval]; ring

@[simp] lemma ev_c (xs : List ℝ) (z : ℤ) : ev xs (Ex.c z) = z := rfl
@[simp] lemma ev_v (xs : List ℝ) (i : ℕ) : ev xs (Ex.v i) = xs.getD i 0 := rfl
@[simp] lemma ev_addE (xs : List ℝ) (a b : Ex) : ev xs (Ex.add a b) = ev xs a + ev xs b := rfl
@[simp] lemma ev_mulE (xs : List ℝ) (a b : Ex) : ev xs (Ex.mul a b) = ev xs a * ev xs b := rfl
@[simp] lemma ev_negE (xs : List ℝ) (a : Ex) : ev xs (Ex.neg a) = - ev xs a := rfl

lemma kcheck_ev {bx : List Bx} {e : Ex} (h : kcheck bx e = true) {xs : List ℝ} (hl : xs.length = bx.length)
    (hB : InBox bx xs) : 0 ≤ ev xs e := kcheck_sound bx e h xs hl hB

namespace FamK
variable (F : FamK)

noncomputable def θv (p1 p2 : ℝ) (k : ℕ) : ℝ := ev [p1, p2] (F.th k) / ev [p1, p2] F.DnE

noncomputable def Pcf (n : ℕ) (p1 p2 : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ :=
  fun i j a b => quadR (F.θv p1 p2) ((i : ℝ) / n) ((j : ℝ) / n) 1 a b

lemma B4_in {w1 w2 p1 p2 : ℝ} (hB : InBox [F.B1, F.B2] [p1, p2]) (h1 : 0 ≤ w1) (h1' : w1 ≤ 1)
    (h2 : 0 ≤ w2) (h2' : w2 ≤ 1) : InBox F.B4 [p1, p2, w1, w2] := by
  simp only [B4, InBox] at hB ⊢
  norm_num
  exact ⟨hB.1, hB.2.1, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩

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

set_option maxHeartbeats 4000000 in
theorem fam_sound (h : F.chk = true) {p1 p2 : ℝ} (hB : InBox [F.B1, F.B2] [p1, p2]) {n : ℕ} (hn : 5 ≤ n)
    (hE : ev [p1, p2] F.E = 1 / n) (hrD : 0 < ev [p1, p2] F.rD)
    (hk1 : F.k1 = 0 ∨ 0 < p1) (hk2 : F.k2 = 0 ∨ 0 < p2) :
    F.Pcf n p1 p2 0 0 0 0 = 0 ∧ 0 ≤ F.Pcf n p1 p2 n n 1 1 ∧
    (∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
      ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1) →
      0 ≤ resChain n (ev [p1, p2] F.rN / ev [p1, p2] F.rD) (F.Pcf n p1 p2) i j a b) ∧
    (n : ℝ) * (F.Pcf n p1 p2 1 0 0 0 + F.Pcf n p1 p2 0 1 0 0) + F.Pcf n p1 p2 0 0 1 0 + F.Pcf n p1 p2 0 0 0 1 < 0 := by
  unfold chk at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hdQ, htwo⟩, hDn⟩, hfix⟩, hbz1⟩, hbz2⟩, hQp⟩, hres⟩ := h
  have hl2 : ([p1, p2] : List ℝ).length = ([F.B1, F.B2] : List Bx).length := rfl
  have tv : ∀ T ∈ F.twoVar, ∀ w1 w2 : ℝ, ev [p1, p2, w1, w2] T = ev [p1, p2] T :=
    fun T hT w1 w2 => twovar_ev T (htwo T hT) p1 p2 w1 w2
  have hD1 := kcheck_ev hDn hl2 hB
  simp only [ev_exs, ev_c, Int.cast_one] at hD1
  have hD : 0 < ev [p1, p2] F.DnE := by linarith
  have hn0 : (0 : ℝ) < n := by have : (5 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hthe : (fun k => ev [p1, p2] (F.th k)) = fun k => ev [p1, p2] F.DnE * F.θv p1 p2 k := by
    funext k; simp only [θv]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Pcf, quadR]
  · have h2 := kcheck_ev hfix hl2 hB
    rw [ev_quadPH] at h2
    simp only [ev_c, Int.cast_one] at h2
    rw [hthe, quadR_scale] at h2
    have h3 : 0 ≤ quadR (F.θv p1 p2) 1 1 1 1 1 := (mul_nonneg_iff_of_pos_left hD).mp h2
    simp only [Pcf, div_self hn0.ne']; exact h3
  · have hsym : ∀ i j a b, F.Pcf n p1 p2 i j a b = F.Pcf n p1 p2 j i b a := by
      intro i j a b; simp only [Pcf]; exact quadR_swap _ _ _ _ _ _
    have canonres : ∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
        ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ((a = 1 ∧ b = 0) ∨ (a = b ∧ j ≤ i)) →
        0 ≤ resChain n (ev [p1, p2] F.rN / ev [p1, p2] F.rD) (F.Pcf n p1 p2) i j a b := by
      intro i j a b hi hj ha hb h0 hcan
      have hab := hres (a, b) (by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
          simp_all)
      obtain ⟨hin, hout⟩ := hab
      simp only at hin hout
      unfold chkInner at hin
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hin
      have hEw : ∀ w1 w2 : ℝ, ev [p1, p2, w1, w2] F.E = 1 / n := fun w1 w2 => by
        rw [tv F.E (by simp [twoVar]) w1 w2, hE]
      have pt_val : ∀ k : ℕ, ∀ w1 w2 : ℝ, ev [p1, p2, w1, w2] (F.pt k) = (k : ℝ) / n := by
        intro k w1 w2; simp only [pt, ev_mulE, ev_c, hEw]; push_cast; ring
      have sideE : ∀ w1 w2 : ℝ, ∀ u : Ex, ev [p1, p2, w1, w2] (F.side u) =
          4 * (1 / (n : ℝ)) + (1 - 4 * (1 / (n : ℝ))) * ev [p1, p2, w1, w2] u := by
        intro w1 w2 u; simp only [side, ev_addE, ev_mulE, ev_exs, ev_c, hEw]; push_cast; ring
      have hjn : (0 : ℝ) ≤ (j : ℝ) / n ∧ (j : ℝ) / n ≤ 1 := ⟨by positivity, by
        rw [div_le_one hn0]; exact_mod_cast hj⟩
      have hin' : (0 : ℝ) ≤ (i : ℝ) / n ∧ (i : ℝ) / n ≤ 1 := ⟨by positivity, by
        rw [div_le_one hn0]; exact_mod_cast hi⟩
      have go : ∀ {X Y : Ex}, F.resAt X Y a b = true → ∀ {w1 w2 : ℝ}, 0 ≤ w1 → w1 ≤ 1 → 0 ≤ w2 → w2 ≤ 1 →
          ev [p1, p2, w1, w2] X = (i : ℝ) / n → ev [p1, p2, w1, w2] Y = (j : ℝ) / n →
          0 ≤ resChain n (ev [p1, p2] F.rN / ev [p1, p2] F.rD) (F.Pcf n p1 p2) i j a b := by
        intro X Y hc w1 w2 h1 h1' h2 h2' hX hY
        have h0' := kcheck_ev hc (by simp [B4]) (F.B4_in hB h1 h1' h2 h2')
        have hQ : ∀ X' Y' a' b', ev [p1, p2, w1, w2] (F.Q4 X' Y' a' b') =
            ev [p1, p2] F.DnE * quadR (F.θv p1 p2) (ev [p1, p2, w1, w2] X') (ev [p1, p2, w1, w2] Y') 1 a' b' := by
          intro X' Y' a' b'
          simp only [Q4, ev_quadPH, ev_c, Int.cast_one]
          have : (fun k => ev [p1, p2, w1, w2] (F.th k)) = fun k => ev [p1, p2] (F.th k) := by
            funext k
            by_cases hk : k < F.N.length
            · apply tv
              simp only [twoVar, th, List.mem_cons, List.mem_map]
              right; right; right; right; right
              exact ⟨F.N[k], List.getElem_mem hk, by simp [List.getD_eq_getElem?_getD, hk]⟩
            · have : F.th k = ex2 [] := by simp [th, List.getD_eq_getElem?_getD, hk]
              rw [this]; rfl
          rw [this, hthe, quadR_scale]
        rw [ev_resUH _ _ _ _ _ _ _ _ _ _ (fun x y a b => ev [p1, p2] F.DnE * quadR (F.θv p1 p2) x y 1 a b) hQ] at h0'
        rw [hX, hY, hEw, tv F.rN (by simp [twoVar]), tv F.rD (by simp [twoVar]), tv F.DnE (by simp [twoVar])] at h0'
        rw [resUR_chain n i j a b (by omega) hi hj ha hb _ _ _ hrD.ne'] at h0'
        have hpos : 0 < ev [p1, p2] F.DnE * ev [p1, p2] F.rD * (1 / (n : ℝ)) ^ 3 := by positivity
        exact (mul_nonneg_iff_of_pos_left hpos).mp h0'
      unfold chkOuter at hout
      by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4
      · rcases hin i hi4 j hj4 with (hz | hz) | hc
        · exact absurd ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩ h0
        · omega
        · exact go hc le_rfl zero_le_one le_rfl zero_le_one (pt_val _ _ _) (pt_val _ _ _)
      · -- i < 4 ≤ j : only (a,b) = (1,0)
        have hne : a ≠ b := by omega
        rw [if_neg hne] at hout
        obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hj
        split_ifs at hout with hmode
        · simp only [Bool.and_eq_true] at hout
          exact go hout.2 hin'.1 hin'.2 hw0 hw1 (by simp) (by rw [sideE]; simpa using hw)
        · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hout
          exact go (hout.1 i hi4).1 le_rfl zero_le_one hw0 hw1 (pt_val _ _ _) (by rw [sideE]; simpa using hw)
      · obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hi
        split_ifs at hout with heq hmode hmode
        · exact go hout hw0 hw1 hjn.1 hjn.2 (by rw [sideE]; simpa using hw) (by simp)
        · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hout
          exact go (hout.1 j hj4) hw0 hw1 le_rfl zero_le_one (by rw [sideE]; simpa using hw) (pt_val _ _ _)
        · simp only [Bool.and_eq_true] at hout
          exact go hout.1 hw0 hw1 hjn.1 hjn.2 (by rw [sideE]; simpa using hw) (by simp)
        · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hout
          exact go (hout.1 j hj4).2 hw0 hw1 le_rfl zero_le_one (by rw [sideE]; simpa using hw) (pt_val _ _ _)
      · obtain ⟨w, hw0, hw1, hw⟩ := side_pt hn (by omega) hi
        obtain ⟨w', hw0', hw1', hw'⟩ := side_pt hn (by omega) hj
        split_ifs at hout with heq hmode hmode
        · exact go hout hw0 hw1 hjn.1 hjn.2 (by rw [sideE]; simpa using hw) (by simp)
        · simp only [Bool.and_eq_true] at hout
          exact go hout.2 hw0 hw1 hw0' hw1' (by rw [sideE]; simpa using hw) (by rw [sideE]; simpa using hw')
        · simp only [Bool.and_eq_true] at hout
          exact go hout.1 hw0 hw1 hjn.1 hjn.2 (by rw [sideE]; simpa using hw) (by simp)
        · simp only [Bool.and_eq_true] at hout
          exact go hout.2 hw0 hw1 hw0' hw1' (by rw [sideE]; simpa using hw) (by rw [sideE]; simpa using hw')
    intro i j a b hi hj ha hb h0 h1
    by_cases hcan : (a = 1 ∧ b = 0) ∨ (a = b ∧ j ≤ i)
    · exact canonres i j a b hi hj ha hb h0 hcan
    · rw [← resChain_swap n _ (F.Pcf n p1 p2) hsym i j a b]
      exact canonres j i b a hj hi hb ha (by omega) (by omega)
  · have hz1 := kcheck_ev hbz1 hl2 hB
    have hz2 := kcheck_ev hbz2 hl2 hB
    simp only [ev_negE] at hz2
    have hz : ev [p1, p2] F.bz = 0 := by linarith
    have hq1 := kcheck_ev hQp hl2 hB
    simp only [ev_exs, ev_mulE, ev_c, Int.cast_one] at hq1
    have hdQ' : (0 : ℝ) < F.dQ := by exact_mod_cast hdQ
    have hq : 0 < ev [p1, p2] F.QE := by
      by_contra hc; push_neg at hc; nlinarith
    have hm : 0 < ev [p1, p2] F.mono := by
      simp only [mono, ev_mulE]
      rw [ev_ex, ev_ex]
      have r1 : ∀ k, (rpow (Ex.v 0) k).eval (fun i => ([p1, p2] : List ℝ).getD i 0) = p1 ^ k := by
        intro k; induction k with
        | zero => simp only [rpow, pow_zero]; show ((1:ℤ):ℝ) = 1; simp
        | succ k ih => simp only [rpow] at ih ⊢; show _ * _ = _; rw [ih]; simp [Ex.eval, pow_succ]
      have r2 : ∀ k, (rpow (Ex.v 1) k).eval (fun i => ([p1, p2] : List ℝ).getD i 0) = p2 ^ k := by
        intro k; induction k with
        | zero => simp only [rpow, pow_zero]; show ((1:ℤ):ℝ) = 1; simp
        | succ k ih => simp only [rpow] at ih ⊢; show _ * _ = _; rw [ih]; simp [Ex.eval, pow_succ]
      rw [r1, r2]
      apply mul_pos
      · rcases hk1 with h | h
        · rw [h]; simp
        · positivity
      · rcases hk2 with h | h
        · rw [h]; simp
        · positivity
    simp only [bz, ev_addE, ev_mulE] at hz
    simp only [bnd, ev_addE, ev_mulE, ev_quadPH, ev_c, Int.cast_one, Int.cast_zero, hE, hthe, quadR_scale] at hz
    have key : ev [p1, p2] F.DnE * (quadR (F.θv p1 p2) (1 / n) 0 1 0 0 + quadR (F.θv p1 p2) 0 (1 / n) 1 0 0 +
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

end FamK
end PC
end
