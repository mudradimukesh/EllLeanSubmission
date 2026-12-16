import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Basic

/-!
# Verified nested dense polynomials over ℤ with a positivity test on boxes

`Coef R` packages computable ring operations on `R` together with a real evaluation `ev : List ℝ → R → ℝ`
that is a ring homomorphism, and two computable box tests (`boxnn`, `boxpos`) with soundness proofs.
`ℤ` is an instance, and `Coef R → Coef (List R)` adds one more (outer) variable.

The box test for a variable `x ∈ [a₁/q, b₁/q]` substitutes `x = (a₁ + b₁ y)/(q (1+y))`, `y ≥ 0`,
multiplies by `(q(1+y))^d` and asks all coefficients (in `y`) to pass the inner test; the right endpoint is
tested separately.  (Nonnegativity of these coefficients is equivalent to nonnegativity of the degree-`d`
Bernstein coefficients.)
-/

namespace PC

/-- A box for one variable: `x ∈ [a/q, b/q]`, degree bound `d`. -/
structure Bx where
  a : ℤ
  b : ℤ
  q : ℤ
  d : ℕ
deriving Repr, Inhabited

def InBox : List Bx → List ℝ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | B :: Bs, x :: xs => ((B.a : ℝ) / B.q ≤ x ∧ x ≤ (B.b : ℝ) / B.q) ∧ InBox Bs xs

class Coef (R : Type) where
  zero : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  ofInt : ℤ → R
  isZ : R → Bool
  boxnn : List Bx → R → Bool
  boxpos : List Bx → R → Bool
  degs : R → List ℕ
  ev : List ℝ → R → ℝ
  ev_zero : ∀ xs, ev xs zero = 0
  ev_add : ∀ xs a b, ev xs (add a b) = ev xs a + ev xs b
  ev_mul : ∀ xs a b, ev xs (mul a b) = ev xs a * ev xs b
  ev_neg : ∀ xs a, ev xs (neg a) = - ev xs a
  ev_ofInt : ∀ xs z, ev xs (ofInt z) = (z : ℝ)
  isZ_ev : ∀ xs a, isZ a = true → ev xs a = 0
  boxnn_ev : ∀ Bs xs a, boxnn Bs a = true → InBox Bs xs → 0 ≤ ev xs a
  boxpos_ev : ∀ Bs xs a, boxpos Bs a = true → InBox Bs xs → 0 < ev xs a

attribute [simp] Coef.ev_zero Coef.ev_add Coef.ev_mul Coef.ev_neg Coef.ev_ofInt

instance : Coef ℤ where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  ofInt := id
  isZ z := z == 0
  boxnn _ z := decide (0 ≤ z)
  boxpos _ z := decide (0 < z)
  degs _ := []
  ev _ z := (z : ℝ)
  ev_zero _ := by simp
  ev_add _ a b := by push_cast; ring
  ev_mul _ a b := by push_cast; ring
  ev_neg _ a := by push_cast; ring
  ev_ofInt _ z := rfl
  isZ_ev _ a h := by simp at h; simp [h]
  boxnn_ev _ _ a h _ := by simp at h; exact_mod_cast h
  boxpos_ev _ _ a h _ := by simp at h; exact_mod_cast h

instance : Coef ℚ where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  ofInt z := (z : ℚ)
  isZ z := z == 0
  boxnn _ z := decide (0 ≤ z)
  boxpos _ z := decide (0 < z)
  degs _ := []
  ev _ z := (z : ℝ)
  ev_zero _ := by simp
  ev_add _ a b := by push_cast; ring
  ev_mul _ a b := by push_cast; ring
  ev_neg _ a := by push_cast; ring
  ev_ofInt _ z := by simp
  isZ_ev _ a h := by simp at h; simp [h]
  boxnn_ev _ _ a h _ := by simp at h; exact_mod_cast h
  boxpos_ev _ _ a h _ := by simp at h; exact_mod_cast h

section Lists
variable {R : Type} [Coef R]
open Coef

def padd : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: padd p q

def pscal (c : R) (q : List R) : List R := q.map (mul c)

def pmul : List R → List R → List R
  | [], _ => []
  | a :: p, q => padd (pscal a q) (zero :: pmul p q)

def ppow (p : List R) : ℕ → List R
  | 0 => [ofInt 1]
  | k + 1 => pmul (ppow p k) p

/-- Horner evaluation at `x`, coefficients evaluated at `xs`. -/
def hor (x : ℝ) (xs : List ℝ) : List R → ℝ
  | [] => 0
  | c :: p => ev xs c + x * hor x xs p

@[simp] lemma hor_nil (x : ℝ) (xs : List ℝ) : hor x xs ([] : List R) = 0 := rfl
@[simp] lemma hor_cons (x : ℝ) (xs : List ℝ) (c : R) (p : List R) :
    hor x xs (c :: p) = ev xs c + x * hor x xs p := rfl

lemma hor_padd (x : ℝ) (xs : List ℝ) : ∀ p q : List R, hor x xs (padd p q) = hor x xs p + hor x xs q
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, hor_padd x xs p q]; ring

lemma hor_pscal (x : ℝ) (xs : List ℝ) (c : R) : ∀ q : List R, hor x xs (pscal c q) = ev xs c * hor x xs q
  | [] => by simp [pscal]
  | b :: q => by
    have := hor_pscal x xs c q
    simp only [pscal, List.map_cons, hor_cons, ev_mul] at *; rw [this]; ring

lemma hor_pmul (x : ℝ) (xs : List ℝ) : ∀ p q : List R, hor x xs (pmul p q) = hor x xs p * hor x xs q
  | [], q => by simp [pmul]
  | a :: p, q => by simp [pmul, hor_padd, hor_pscal, hor_pmul x xs p q]; ring

lemma hor_ppow (x : ℝ) (xs : List ℝ) (p : List R) : ∀ k, hor x xs (ppow p k) = (hor x xs p) ^ k
  | 0 => by simp [ppow]
  | k + 1 => by simp [ppow, hor_pmul, hor_ppow x xs p k, pow_succ]

lemma hor_nonneg {x : ℝ} (hx : 0 ≤ x) (xs : List ℝ) :
    ∀ p : List R, (∀ c ∈ p, 0 ≤ ev xs c) → 0 ≤ hor x xs p
  | [], _ => by simp
  | c :: p, h => by
    simp only [hor_cons]
    have h1 := h c (by simp)
    have h2 := hor_nonneg hx xs p (fun d hd => h d (by simp [hd]))
    positivity

lemma hor_pos {x : ℝ} (hx : 0 ≤ x) (xs : List ℝ) :
    ∀ p : List R, p ≠ [] → (∀ c ∈ p, 0 < ev xs c) → 0 < hor x xs p
  | [], h, _ => absurd rfl h
  | c :: p, _, h => by
    simp only [hor_cons]
    have h1 := h c (by simp)
    have h2 := hor_nonneg hx xs p (fun d hd => (h d (by simp [hd])).le)
    positivity

lemma hor_isZ (x : ℝ) (xs : List ℝ) : ∀ p : List R, p.all isZ = true → hor x xs p = 0
  | [], _ => by simp
  | c :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [isZ_ev xs c h.1, hor_isZ x xs p h.2]

/-- drop trailing (syntactically) zero coefficients -/
def ptrim : List R → List R
  | [] => []
  | c :: p => if (ptrim p).isEmpty && isZ c then [] else c :: ptrim p

lemma hor_ptrim (x : ℝ) (xs : List ℝ) : ∀ p : List R, hor x xs (ptrim p) = hor x xs p
  | [] => rfl
  | c :: p => by
    have ih := hor_ptrim x xs p
    unfold ptrim
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [hor_cons, ← ih, h.1, isZ_ev xs c h.2]; simp
    · rw [hor_cons, hor_cons, ih]

def mergeMax : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => max a b :: mergeMax l m

/-- `Σ_j p_j (a + b Y)^(j+j0) (q + q Y)^(d-j-j0)` -/
def bsubAux (a b q : ℤ) (d : ℕ) : ℕ → List R → List R
  | _, [] => []
  | j, c :: p => padd (pscal c (pmul (ppow [ofInt a, ofInt b] j) (ppow [ofInt q, ofInt q] (d - j))))
      (bsubAux a b q d (j + 1) p)

/-- `q^d p(b/q) = Σ_j p_j b^j q^(d-j)` -/
def endAux (b q : ℤ) (d : ℕ) : ℕ → List R → R
  | _, [] => zero
  | j, c :: p => add (mul (ofInt (b ^ j * q ^ (d - j))) c) (endAux b q d (j + 1) p)

lemma hor_bsubAux (a b q : ℤ) (d : ℕ) (x y : ℝ) (xs : List ℝ)
    (hxy : (a : ℝ) + b * y = q * (1 + y) * x) :
    ∀ (p : List R) (j : ℕ), j + p.length ≤ d + 1 →
      hor y xs (bsubAux a b q d j p) = ((q : ℝ) * (1 + y)) ^ d * x ^ j * hor x xs p
  | [], j, _ => by simp [bsubAux]
  | c :: p, j, h => by
    simp only [List.length_cons] at h
    have ih := hor_bsubAux a b q d x y xs hxy p (j + 1) (by omega)
    have hA : hor y xs ([ofInt a, ofInt b] : List R) = q * (1 + y) * x := by simp; linarith
    have hQ : hor y xs ([ofInt q, ofInt q] : List R) = q * (1 + y) := by simp; ring
    simp only [bsubAux, hor_padd, hor_pscal, hor_pmul, hor_ppow, ih, hA, hQ, hor_cons]
    obtain ⟨k, rfl⟩ : ∃ k, d = j + k := ⟨d - j, by omega⟩
    rw [show j + k - j = k by omega]
    simp only [mul_pow, pow_add]
    ring

lemma ev_endAux (b q : ℤ) (d : ℕ) (xs : List ℝ) (hq : (q : ℝ) ≠ 0) :
    ∀ (p : List R) (j : ℕ), j + p.length ≤ d + 1 →
      ev xs (endAux b q d j p) = (q : ℝ) ^ d * ((b : ℝ) / q) ^ j * hor ((b : ℝ) / q) xs p
  | [], j, _ => by simp [endAux]
  | c :: p, j, h => by
    simp only [List.length_cons] at h
    have ih := ev_endAux b q d xs hq p (j + 1) (by omega)
    simp only [endAux, ev_add, ev_mul, ev_ofInt, ih, hor_cons]
    obtain ⟨k, rfl⟩ : ∃ k, d = j + k := ⟨d - j, by omega⟩
    rw [show j + k - j = k by omega]
    push_cast
    rw [div_pow, div_pow]
    field_simp
    ring

def lboxnn (Bs : List Bx) (p0 : List R) : Bool :=
  let p := ptrim p0
  match Bs with
  | [] => false
  | B :: Bs' => decide (0 < B.q) && decide (B.a < B.b) && decide (p.length ≤ B.d + 1) &&
      (bsubAux B.a B.b B.q B.d 0 p).all (boxnn Bs') && boxnn Bs' (endAux B.b B.q B.d 0 p)

def lboxpos (Bs : List Bx) (p0 : List R) : Bool :=
  let p := ptrim p0
  match Bs with
  | [] => false
  | B :: Bs' => decide (0 < B.q) && decide (B.a < B.b) && decide (p.length ≤ B.d + 1) &&
      !(bsubAux B.a B.b B.q B.d 0 p).isEmpty &&
      (bsubAux B.a B.b B.q B.d 0 p).all (boxpos Bs') && boxpos Bs' (endAux B.b B.q B.d 0 p)

/-- core of the soundness argument for one variable -/
lemma box_core (B : Bx) (x : ℝ) (xs : List ℝ) (p : List R) (hq : 0 < B.q) (hab : B.a < B.b)
    (hlen : p.length ≤ B.d + 1) (hx : (B.a : ℝ) / B.q ≤ x ∧ x ≤ (B.b : ℝ) / B.q)
    (P : ℝ → Prop) (hP : ∀ c : ℝ, ∀ t : ℝ, 0 < t → P (t * c) → P c)
    (hin : ∀ y, 0 ≤ y → P (hor y xs (bsubAux B.a B.b B.q B.d 0 p)))
    (hend : P (ev xs (endAux B.b B.q B.d 0 p))) :
    P (hor x xs p) := by
  have hq' : (0 : ℝ) < B.q := by exact_mod_cast hq
  have hab' : (B.a : ℝ) / B.q < (B.b : ℝ) / B.q := by
    apply div_lt_div_of_pos_right _ hq'; exact_mod_cast hab
  rcases eq_or_lt_of_le hx.2 with heq | hlt
  · rw [ev_endAux B.b B.q B.d xs hq'.ne' p 0 (by omega), ← heq] at hend
    simp only [pow_zero, mul_one] at hend
    exact hP _ _ (by positivity) hend
  · have h1 : (B.a : ℝ) ≤ B.q * x := by rw [div_le_iff₀ hq'] at hx; linarith [hx.1]
    have h2 : B.q * x < (B.b : ℝ) := by rw [lt_div_iff₀ hq'] at hlt; linarith
    set y := (B.q * x - B.a) / (B.b - B.q * x)
    have hy : 0 ≤ y := div_nonneg (by linarith) (by linarith)
    have hne : (B.b : ℝ) - B.q * x ≠ 0 := by linarith
    have hxy : (B.a : ℝ) + B.b * y = B.q * (1 + y) * x := by
      simp only [y]; field_simp; ring
    have := hin y hy
    rw [hor_bsubAux B.a B.b B.q B.d x y xs hxy p 0 (by omega)] at this
    simp only [pow_zero, mul_one] at this
    exact hP _ _ (by positivity) this

instance instCoefList : Coef (List R) where
  zero := []
  add := padd
  mul := pmul
  neg p := p.map neg
  ofInt z := [ofInt z]
  isZ p := p.all isZ
  boxnn := lboxnn
  boxpos := lboxpos
  degs p := ((ptrim p).length - 1) :: p.foldl (fun acc c => mergeMax acc (degs c)) []
  ev xs p := hor (xs.headD 0) xs.tail p
  ev_zero _ := rfl
  ev_add _ a b := hor_padd _ _ a b
  ev_mul _ a b := hor_pmul _ _ a b
  ev_neg xs a := by
    induction a with
    | nil => simp
    | cons c p ih => simp only [List.map_cons, hor_cons, ev_neg, ih]; ring
  ev_ofInt _ z := by simp
  isZ_ev _ a h := hor_isZ _ _ a h
  boxnn_ev Bs xs p h hB := by
    match Bs, xs, hB with
    | B :: Bs', x :: xs', hB =>
      simp only [lboxnn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hq, hab⟩, hlen⟩, hall⟩, hend⟩ := h
      simp only [List.headD_cons, List.tail_cons]
      rw [← hor_ptrim]
      apply box_core B x xs' (ptrim p) hq hab hlen hB.1 (fun v => 0 ≤ v)
      · intro c t ht h; exact (mul_nonneg_iff_of_pos_left ht).mp h
      · intro y hy; exact hor_nonneg hy xs' _ (fun c hc => boxnn_ev Bs' xs' c (hall c hc) hB.2)
      · exact boxnn_ev Bs' xs' _ hend hB.2
  boxpos_ev Bs xs p h hB := by
    match Bs, xs, hB with
    | B :: Bs', x :: xs', hB =>
      simp only [lboxpos, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      obtain ⟨⟨⟨⟨⟨hq, hab⟩, hlen⟩, hne⟩, hall⟩, hend⟩ := h
      simp only [List.headD_cons, List.tail_cons]
      rw [← hor_ptrim]
      apply box_core B x xs' (ptrim p) hq hab hlen hB.1 (fun v => 0 < v)
      · intro c t ht h; exact (mul_pos_iff_of_pos_left ht).mp h
      · intro y hy; exact hor_pos hy xs' _ hne (fun c hc => boxpos_ev Bs' xs' c (hall c hc) hB.2)
      · exact boxpos_ev Bs' xs' _ hend hB.2

/-- box test with the degree bounds filled in automatically -/
def boxnnA (Bs : List Bx) (p : List R) : Bool :=
  boxnn (List.zipWith (fun (B : Bx) d => { B with d := d }) Bs (degs p ++ List.replicate Bs.length 0)) p

def boxposA (Bs : List Bx) (p : List R) : Bool :=
  boxpos (List.zipWith (fun (B : Bx) d => { B with d := d }) Bs (degs p ++ List.replicate Bs.length 0)) p

end Lists
end PC
