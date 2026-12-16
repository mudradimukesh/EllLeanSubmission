import EllFormal.ResPoly

/-!
# Per-`n` certificates (fixed `ℓ_{2n+2}`, all `r > 1`)

A piece covers an interval of `r` (variable `v = r`) or a tail `r ≥ R` (variable `v = s = 1/r`).
On a piece, `Pc i j a b = P_{ijab}(v) / L` where `P_{ijab}` are univariate integer polynomials.
The checker `chkPiece` verifies, by exact integer arithmetic, all the conditions needed by
`suppression_of_lumped_cert` + `lumped_of_resChain`, and `chkN` checks that the pieces cover `(1,∞)`.
-/

open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false

namespace PC
open Coef

abbrev P1 := List ℚ

structure PieceN where
  inf : Bool
  bx : Bx
  L : ℤ
  tab : Array P1
  bc : ℤ
  bk : ℕ
  bQ : P1
deriving Inhabited

def sidx (n i j a b : ℕ) : ℕ := ((i * (n + 1) + j) * 2 + a) * 2 + b

def PieceN.Pf (pc : PieceN) (n : ℕ) (i j a b : ℕ) : P1 :=
  if i ≤ n ∧ j ≤ n ∧ a ≤ 1 ∧ b ≤ 1 then pc.tab.getD (sidx n i j a b) [] else []

def PieceN.rN (pc : PieceN) : P1 := if pc.inf then [1] else [0, 1]
def PieceN.rD (pc : PieceN) : P1 := if pc.inf then [0, 1] else [1]

def PieceN.bnd (pc : PieceN) (n : ℕ) : P1 :=
  add (add (mul (ofInt (n : ℤ)) (add (pc.Pf n 1 0 0 0) (pc.Pf n 0 1 0 0))) (pc.Pf n 0 0 1 0)) (pc.Pf n 0 0 0 1)

def transient (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (n + 1)).flatMap fun i => (List.range (n + 1)).flatMap fun j =>
    [(i, j, 0, 0), (i, j, 0, 1), (i, j, 1, 0), (i, j, 1, 1)]).filter
    fun s => !(s = (0, 0, 0, 0) || s = (n, n, 1, 1))

def chkPiece (n : ℕ) (pc : PieceN) : Bool :=
  decide (0 < pc.L) &&
  isZ (pc.Pf n 0 0 0 0) &&
  boxnn [pc.bx] (pc.Pf n n n 1 1) &&
  decide (pc.bk = 0 ∨ (if pc.inf then pc.bc ≤ 0 else pc.bc ≤ 1)) &&
  isZ (add (pc.bnd n) (mul (ppow [ofInt (-pc.bc), ofInt 1] pc.bk) pc.bQ)) &&
  boxpos [pc.bx] pc.bQ &&
  (transient n).all fun s =>
    boxnn [pc.bx] (resGH n s.1 s.2.1 s.2.2.1 s.2.2.2 pc.rN pc.rD (ofInt pc.L) (pc.Pf n))

/-- coverage: `cur` is the current left end `num/den` (a rational `> 0`) -/
def chkCover : List PieceN → ℤ → ℤ → Bool
  | [], _, _ => false
  | pc :: ps, num, den =>
    decide (0 < pc.bx.q) &&
    if pc.inf then ps.isEmpty && decide (pc.bx.a = 0) && decide (pc.bx.q * den ≤ pc.bx.b * num) && decide (0 < num)
    else decide (pc.bx.a * den ≤ num * pc.bx.q) && chkCover ps pc.bx.b pc.bx.q

def chkN (n : ℕ) (ps : List PieceN) : Bool :=
  decide (2 ≤ n) && chkCover ps 1 1 && ps.all (chkPiece n)

/-! ## Soundness -/

def InPiece (pc : PieceN) (r : ℝ) : Prop :=
  InBox [pc.bx] [if pc.inf then r⁻¹ else r]

lemma cover_sound : ∀ (ps : List PieceN) (num den : ℤ), chkCover ps num den = true → 0 < den →
    ∀ r : ℝ, (num : ℝ) / den ≤ r → ∃ pc ∈ ps, InPiece pc r
  | [], _, _, h, _, _, _ => by simp [chkCover] at h
  | pc :: ps, num, den, h, hden, r, hr => by
    unfold chkCover at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, h⟩ := h
    have hq' : (0 : ℝ) < pc.bx.q := by exact_mod_cast hq
    have hd : (0 : ℝ) < den := by exact_mod_cast hden
    by_cases hinf : pc.inf
    · simp only [hinf, if_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨_, ha⟩, hb⟩, hnum⟩ := h
      refine ⟨pc, by simp, ?_⟩
      simp only [InPiece, hinf, if_true, InBox, and_true]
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
        simp only [InPiece, hinf, Bool.false_eq_true, if_false, InBox, and_true]
        exact ⟨le_trans ha' hr, hrb⟩
      · obtain ⟨pc', hm, hp⟩ := cover_sound ps pc.bx.b pc.bx.q hc hq r (by linarith [not_le.mp hrb])
        exact ⟨pc', by simp [hm], hp⟩

lemma mem_transient {n i j a b : ℕ} (hi : i ≤ n) (hj : j ≤ n) (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0)) (h1 : ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1)) :
    (i, j, a, b) ∈ transient n := by
  simp only [transient, List.mem_filter, List.mem_flatMap, List.mem_range, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_false_iff_not, Prod.mk.injEq]
  refine ⟨⟨i, by omega, j, by omega, ?_⟩, by tauto, by tauto⟩
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp

@[simp] lemma ev_rat (xs : List ℝ) (z : ℚ) : ev xs z = (z : ℝ) := rfl

@[simp] lemma ev_P1 (xs : List ℝ) (p : P1) : ev xs p = hor (xs.headD 0) xs.tail p := rfl

theorem chkPiece_sound (n : ℕ) (hn : 2 ≤ n) (pc : PieceN) (h : chkPiece n pc = true) (r : ℝ) (hr : 1 < r)
    (hin : InPiece pc r) :
    let v := if pc.inf then r⁻¹ else r
    let Pc : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j a b => ev [v] (pc.Pf n i j a b) / pc.L
    Pc 0 0 0 0 = 0 ∧ 0 ≤ Pc n n 1 1 ∧
    (∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
      ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1) → 0 ≤ resChain n r Pc i j a b) ∧
    (n : ℝ) * (Pc 1 0 0 0 + Pc 0 1 0 0) + Pc 0 0 1 0 + Pc 0 0 0 1 < 0 := by
  intro v Pc
  unfold chkPiece at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hL, hext⟩, hfix⟩, hbc⟩, hbz⟩, hbq⟩, hres⟩ := h
  have hL' : (0 : ℝ) < pc.L := by exact_mod_cast hL
  have hr0 : 0 < r := by linarith
  have hv : 0 < v := by simp only [v]; split_ifs <;> positivity
  have hB : InBox [pc.bx] [v] := hin
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pc]; rw [isZ_ev [v] _ hext]; simp
  · simp only [Pc]; exact div_nonneg (boxnn_ev _ _ _ hfix hB) hL'.le
  · intro i j a b hi hj ha hb h0 h1
    have hm := hres _ (mem_transient hi hj ha hb h0 h1)
    have h2 := boxnn_ev _ [v] _ hm hB
    have hrD : ev [v] pc.rD ≠ 0 := by
      simp only [PieceN.rD]; split_ifs <;> simp [hv.ne']
    rw [ev_resGH [v] n i j a b pc.rN pc.rD (ofInt pc.L) (pc.Pf n) (pc.L : ℝ) Pc
      (fun i j a b => by simp only [Pc]; field_simp) (by simp) hrD] at h2
    have hrat : ev [v] pc.rN / ev [v] pc.rD = r := by
      simp only [PieceN.rN, PieceN.rD, v]; split_ifs <;> simp
    rw [hrat] at h2
    have hpos : 0 < (pc.L : ℝ) * ev [v] pc.rD := by
      apply mul_pos hL'; simp only [PieceN.rD]; split_ifs <;> simp [hv]
    exact (mul_nonneg_iff_of_pos_left hpos).mp h2
  · have hz := isZ_ev [v] _ hbz
    have hQ := boxpos_ev _ [v] _ hbq hB
    simp only [ev_add, ev_mul, ev_ofInt, hor_ppow] at hz
    have hF : 0 < hor v [] ([ofInt (-pc.bc), ofInt 1] : P1) ^ pc.bk := by
      rcases hbc with h0 | h0
      · rw [h0]; simp
      · apply pow_pos; simp only [hor_cons, hor_nil, ev_ofInt]; push_cast
        simp only [v] at hv ⊢
        split_ifs at h0 hv ⊢ with hi
        · have : (pc.bc : ℝ) ≤ 0 := by exact_mod_cast h0
          nlinarith
        · have : (pc.bc : ℝ) ≤ 1 := by exact_mod_cast h0
          nlinarith
    simp only [PieceN.bnd, ev_add, ev_mul, ev_ofInt] at hz
    simp only [Pc]
    have key : ((n : ℝ) * (ev [v] (pc.Pf n 1 0 0 0) + ev [v] (pc.Pf n 0 1 0 0)) + ev [v] (pc.Pf n 0 0 1 0)
        + ev [v] (pc.Pf n 0 0 0 1)) < 0 := by
      simp only [ev_P1, List.headD_cons, List.tail_cons] at hz hQ ⊢
      rw [hor_ppow] at hz; push_cast at hz
      nlinarith [mul_pos hF hQ]
    have e : ∀ X1 X2 X3 X4 L : ℝ, (n : ℝ) * (X1 / L + X2 / L) + X3 / L + X4 / L = ((n : ℝ) * (X1 + X2) + X3 + X4) / L := by
      intros; ring
    rw [e]
    exact div_neg_of_neg_of_pos key hL'

/-- **Per-`n` theorem.** A passing certificate proves that `ℓ_{2n+2}` suppresses selection. -/
theorem suppress_of_chkN (n : ℕ) (ps : List PieceN) (h : chkN n ps = true) (r : ℝ) (hr : 1 < r)
    {x : Finset (LV n) → ℝ} (hx : (G n).IsFixation r x) :
    (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  unfold chkN at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hcov⟩, hall⟩ := h
  obtain ⟨pc, hpc, hin⟩ := cover_sound ps 1 1 hcov one_pos r (by simp; exact hr.le)
  obtain ⟨h0, h1, hres, hneg⟩ := chkPiece_sound n hn pc (hall pc hpc) r hr hin
  set Pc : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j a b => ev [if pc.inf then r⁻¹ else r] (pc.Pf n i j a b) / pc.L
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                         linarith
  apply suppression_of_lumped_cert hn hr hx (fun a b c d => ((n : ℝ) - 1) * Pc a b c d)
  · simp only [Pc] at h0 ⊢; rw [h0]; ring
  · exact mul_nonneg hn1.le h1
  · intro cA cB hA hB hcA hcB hhA hhB h0' h1'
    exact lumped_of_resChain hn (by linarith) Pc cA cB hA hB hcA hcB hhA hhB (hres cA cB hA hB hcA hcB hhA hhB h0' h1')
  · have := mul_neg_of_pos_of_neg hn1 hneg
    linarith [this]

end PC
