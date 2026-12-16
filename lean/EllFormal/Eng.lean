import EllFormal.Poly

/-!
# Kernel-efficient polynomial positivity: expression trees + Kronecker substitution

`kcheck bx e` decides (sufficiently) that the polynomial given by the expression tree `e` is `≥ 0` on the box `bx`,
by evaluating the box-transformed polynomial `H(y) = Π (q_i(1+y_i))^{D_i} · e((a_i+b_i y_i)/(q_i(1+y_i)))` at a single
integer point `y_i = B^{S_i}` and checking that all base-`B` digits are small and nonnegative.  All arithmetic is on
(big) integers, which the Lean kernel performs with GMP.
-/

namespace PC
open Coef

inductive Ex where
  | c : ℤ → Ex
  | v : ℕ → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | neg : Ex → Ex

namespace Ex

noncomputable def eval (ρ : ℕ → ℝ) : Ex → ℝ
  | c z => z
  | v i => ρ i
  | add a b => eval ρ a + eval ρ b
  | mul a b => eval ρ a * eval ρ b
  | neg a => - eval ρ a

def evc {R : Type} [Coef R] (ρ : ℕ → R) : Ex → R
  | c z => ofInt z
  | v i => ρ i
  | add a b => Coef.add (evc ρ a) (evc ρ b)
  | mul a b => Coef.mul (evc ρ a) (evc ρ b)
  | neg a => Coef.neg (evc ρ a)

lemma ev_evc {R : Type} [Coef R] (xs : List ℝ) (ρ : ℕ → R) (e : Ex) :
    ev xs (evc ρ e) = eval (fun i => ev xs (ρ i)) e := by
  induction e <;> simp [evc, eval, *]

/-- the absolute-value tree (majorant) -/
def ab : Ex → Ex
  | c z => c (z.natAbs : ℤ)
  | v i => v i
  | add a b => add (ab a) (ab b)
  | mul a b => mul (ab a) (ab b)
  | neg a => ab a

/-- degree vector (entry `k` bounds the degree in variable `k`) -/
def pmax : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => max a b :: pmax l m

def psum : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => (a + b) :: psum l m

def unitv (i : ℕ) : List ℕ := List.replicate i 0 ++ [1]

def dg : Ex → List ℕ
  | c _ => []
  | v i => unitv i
  | add a b => pmax (dg a) (dg b)
  | mul a b => psum (dg a) (dg b)
  | neg a => dg a

end Ex

noncomputable instance instCoefEx : Coef Ex where
  zero := .c 0
  add := .add
  mul := .mul
  neg := .neg
  ofInt := .c
  isZ _ := false
  boxnn _ _ := false
  boxpos _ _ := false
  degs _ := []
  ev xs e := Ex.eval (fun i => xs.getD i 0) e
  ev_zero _ := by simp [Ex.eval]
  ev_add _ _ _ := rfl
  ev_mul _ _ _ := rfl
  ev_neg _ _ := rfl
  ev_ofInt _ _ := rfl
  isZ_ev _ _ h := by simp at h
  boxnn_ev _ _ _ h _ := by simp at h
  boxpos_ev _ _ _ h _ := by simp at h

noncomputable instance instCoefReal : Coef ℝ where
  zero := 0
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  ofInt z := z
  isZ _ := false
  boxnn _ _ := false
  boxpos _ _ := false
  degs _ := []
  ev _ x := x
  ev_zero _ := rfl
  ev_add _ _ _ := rfl
  ev_mul _ _ _ := rfl
  ev_neg _ _ := rfl
  ev_ofInt _ _ := rfl
  isZ_ev _ _ h := by simp at h
  boxnn_ev _ _ _ h _ := by simp at h
  boxpos_ev _ _ _ h _ := by simp at h

@[simp] lemma realAdd (a b : ℝ) : Coef.add a b = a + b := rfl
@[simp] lemma realMul (a b : ℝ) : Coef.mul a b = a * b := rfl
@[simp] lemma realNeg (a : ℝ) : Coef.neg a = -a := rfl
@[simp] lemma realOfInt (z : ℤ) : (Coef.ofInt z : ℝ) = z := rfl

section Hom
variable {R : Type} [Coef R]

def rpow (x : R) : ℕ → R
  | 0 => ofInt 1
  | k + 1 => Coef.mul (rpow x k) x

/-- `Π_k Z (k0+k) ^ (D_k - d_k)` -/
def zp (Z : ℕ → R) : ℕ → List ℕ → List ℕ → R
  | _, [], _ => ofInt 1
  | k, D :: Ds, [] => Coef.mul (rpow (Z k) D) (zp Z (k + 1) Ds [])
  | k, D :: Ds, d :: ds => Coef.mul (rpow (Z k) (D - d)) (zp Z (k + 1) Ds ds)

/-- homogeneous evaluation, returning (degree vector, value) -/
def homP (U Z : ℕ → R) : Ex → List ℕ × R
  | .c z => ([], ofInt z)
  | .v i => (Ex.unitv i, U i)
  | .add a b =>
    let pa := homP U Z a
    let pb := homP U Z b
    let D := Ex.pmax pa.1 pb.1
    (D, Coef.add (Coef.mul pa.2 (zp Z 0 D pa.1)) (Coef.mul pb.2 (zp Z 0 D pb.1)))
  | .mul a b =>
    let pa := homP U Z a
    let pb := homP U Z b
    (Ex.psum pa.1 pb.1, Coef.mul pa.2 pb.2)
  | .neg a => let pa := homP U Z a; (pa.1, Coef.neg pa.2)

lemma homP_fst (U Z : ℕ → R) (e : Ex) : (homP U Z e).1 = e.dg := by
  induction e <;> simp [homP, Ex.dg, *]

lemma ev_rpow (xs : List ℝ) (x : R) (k : ℕ) : ev xs (rpow x k) = (ev xs x) ^ k := by
  induction k <;> simp [rpow, *, pow_succ]

lemma rpow_real (x : ℝ) (k : ℕ) : rpow x k = x ^ k := by
  induction k <;> simp [rpow, *, pow_succ]

lemma ev_zp (xs : List ℝ) (Z : ℕ → R) : ∀ (k : ℕ) (D d : List ℕ),
    ev xs (zp Z k D d) = zp (R := ℝ) (fun i => ev xs (Z i)) k D d
  | _, [], _ => by simp [zp]
  | k, D :: Ds, [] => by
    simp only [zp, ev_mul, ev_rpow, ev_zp xs Z (k + 1) Ds [], realMul, rpow_real]
  | k, D :: Ds, d :: ds => by
    simp only [zp, ev_mul, ev_rpow, ev_zp xs Z (k + 1) Ds ds, realMul, rpow_real]

lemma ev_homP (xs : List ℝ) (U Z : ℕ → R) (e : Ex) :
    ev xs (homP U Z e).2 = (homP (R := ℝ) (fun i => ev xs (U i)) (fun i => ev xs (Z i)) e).2 := by
  induction e with
  | c z => simp [homP]
  | v i => simp [homP]
  | add a b iha ihb =>
    simp only [homP, ev_add, ev_mul, iha, ihb, ev_zp, homP_fst, realAdd, realMul]
  | mul a b iha ihb => simp only [homP, ev_mul, iha, ihb, realMul]
  | neg a iha => simp only [homP, ev_neg, iha, realNeg]

end Hom

/-! ## Real semantics of the homogeneous evaluation -/

section RealSem



/-- `Π_k Z(k0+k)^{D_k}` -/
noncomputable def zall (Z : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | k, D :: Ds => Z k ^ D * zall Z (k + 1) Ds

/-- pointwise `≤` of degree vectors (missing entries are 0) -/
def DLe : List ℕ → List ℕ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: l, b :: m => a ≤ b ∧ DLe l m

lemma dle_pmax_left : ∀ l m : List ℕ, DLe l (Ex.pmax l m)
  | [], _ => trivial
  | a :: l, [] => ⟨le_rfl, dle_refl l⟩
  | a :: l, b :: m => ⟨le_max_left _ _, dle_pmax_left l m⟩
where dle_refl : ∀ l : List ℕ, DLe l l
  | [] => trivial
  | a :: l => ⟨le_rfl, dle_refl l⟩

lemma dle_pmax_right : ∀ l m : List ℕ, DLe m (Ex.pmax l m)
  | [], m => dle_pmax_left.dle_refl m
  | a :: l, [] => trivial
  | a :: l, b :: m => ⟨le_max_right _ _, dle_pmax_right l m⟩

lemma zall_zp (Z : ℕ → ℝ) : ∀ (k : ℕ) (D d : List ℕ), DLe d D →
    zall Z k d * zp (R := ℝ) Z k D d = zall Z k D
  | _, [], [], _ => by simp [zall, zp]
  | _, [], _ :: _, h => absurd h (by simp [DLe])
  | k, D :: Ds, [], _ => by
    have := zall_zp Z (k + 1) Ds [] trivial
    simp only [zall, zp, realMul, rpow_real, one_mul] at this ⊢
    rw [this]
  | k, D :: Ds, d :: ds, h => by
    obtain ⟨h1, h2⟩ := h
    have := zall_zp Z (k + 1) Ds ds h2
    simp only [zall, zp, realMul, rpow_real] at this ⊢
    rw [← this]
    have : Z k ^ D = Z k ^ d * Z k ^ (D - d) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring

lemma zall_psum (Z : ℕ → ℝ) : ∀ (k : ℕ) (l m : List ℕ),
    zall Z k (Ex.psum l m) = zall Z k l * zall Z k m
  | _, [], m => by simp [Ex.psum, zall]
  | _, a :: l, [] => by simp only [Ex.psum, zall, mul_one]
  | k, a :: l, b :: m => by
    simp only [Ex.psum, zall, zall_psum Z (k + 1) l m, pow_add]; ring

lemma zall_unitv (Z : ℕ → ℝ) : ∀ (i k : ℕ), zall Z k (Ex.unitv i) = Z (k + i)
  | 0, k => by simp [Ex.unitv, zall]
  | i + 1, k => by
    have := zall_unitv Z i (k + 1)
    simp only [Ex.unitv, List.replicate_succ, List.cons_append, zall, pow_zero, one_mul] at this ⊢
    rw [this]; ring_nf

theorem homP_real (U Z : ℕ → ℝ) (hZ : ∀ i, Z i ≠ 0) (e : Ex) :
    (homP U Z e).2 = zall Z 0 e.dg * e.eval (fun i => U i / Z i) := by
  induction e with
  | c z => simp [homP, Ex.dg, zall, Ex.eval]
  | v i => simp only [homP, Ex.dg, Ex.eval, zall_unitv, zero_add]; rw [mul_div_cancel₀ _ (hZ i)]
  | add a b iha ihb =>
    simp only [homP, homP_fst, realAdd, realMul, iha, ihb, Ex.dg, Ex.eval]
    have h1 := zall_zp Z 0 _ _ (dle_pmax_left a.dg b.dg)
    have h2 := zall_zp Z 0 _ _ (dle_pmax_right a.dg b.dg)
    have e1 : zall Z 0 (Ex.pmax a.dg b.dg) * a.eval (fun i => U i / Z i) =
        zall Z 0 a.dg * zp (R := ℝ) Z 0 (Ex.pmax a.dg b.dg) a.dg * a.eval (fun i => U i / Z i) := by rw [h1]
    have e2 : zall Z 0 (Ex.pmax a.dg b.dg) * b.eval (fun i => U i / Z i) =
        zall Z 0 b.dg * zp (R := ℝ) Z 0 (Ex.pmax a.dg b.dg) b.dg * b.eval (fun i => U i / Z i) := by rw [h2]
    rw [mul_add, e1, e2]; ring
  | mul a b iha ihb =>
    simp only [homP, homP_fst, realMul, iha, ihb, Ex.dg, Ex.eval, zall_psum]; ring
  | neg a iha => simp only [homP, homP_fst, realNeg, iha, Ex.dg, Ex.eval]; ring

end RealSem
end PC

/-! ## Abstract nested polynomials and the Kronecker digit argument -/

namespace PC
open Coef

def NL : ℕ → Type
  | 0 => ℤ
  | m + 1 => List (NL m)

@[reducible] def NL.l {m : ℕ} (p : NL (m + 1)) : List (NL m) := p
@[reducible] def NL.z (p : NL 0) : ℤ := p

instance cNL : (m : ℕ) → Coef (NL m)
  | 0 => (inferInstance : Coef ℤ)
  | m + 1 => @instCoefList (NL m) (cNL m)

/-- the variable `x_i` in `NL m` -/
def xv : (m : ℕ) → ℕ → NL m
  | 0, _ => (0 : ℤ)
  | m + 1, 0 => ([Coef.zero, Coef.ofInt 1] : List (NL m))
  | m + 1, i + 1 => ([xv m i] : List (NL m))

lemma ev_xv : ∀ (m i : ℕ) (xs : List ℝ), i < m → xs.length = m → ev xs (xv m i) = xs.getD i 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, 0, x :: xs, _, _ => by
    show hor x xs ([Coef.zero, Coef.ofInt 1] : List (NL m)) = _
    simp
  | m + 1, i + 1, x :: xs, h, hl => by
    show hor x xs ([xv m i] : List (NL m)) = _
    simp only [hor_cons, hor_nil, mul_zero, add_zero, List.getD_cons_succ]
    exact ev_xv m i xs (by omega) (by simpa using hl)
  | m + 1, _, [], _, hl => by simp at hl

/-- leaves (integer coefficients) satisfy `P` -/
def Leaves (P : ℤ → Prop) : (m : ℕ) → NL m → Prop
  | 0, z => P z.z
  | m + 1, p => ∀ c ∈ p.l, Leaves P m c

/-- shape: at depth `k` all coefficient lists have length `≤ D_k + 1` -/
def Shape : (m : ℕ) → List ℕ → NL m → Prop
  | 0, _, _ => True
  | m + 1, D, p => p.l.length ≤ D.headD 0 + 1 ∧ ∀ c ∈ p.l, Shape m D.tail c

/-- domination with equal shapes: `|p| ≤ q` leafwise -/
def Dom : (m : ℕ) → NL m → NL m → Prop
  | 0, p, q => |p.z| ≤ q.z
  | m + 1, p, q => List.Forall₂ (Dom m) p.l q.l

/-- integer evaluation (Horner) at an integer point -/
def evZ : (m : ℕ) → List ℤ → NL m → ℤ
  | 0, _, z => z.z
  | m + 1, ys, p => p.l.foldr (fun c acc => evZ m ys.tail c + ys.headD 0 * acc) 0

lemma evZ_cast : ∀ (m : ℕ) (ys : List ℤ) (p : NL m),
    (evZ m ys p : ℝ) = ev (ys.map (Int.cast : ℤ → ℝ)) p
  | 0, _, z => rfl
  | m + 1, ys, p => by
    show ((p.l.foldr (fun c acc => evZ m ys.tail c + ys.headD 0 * acc) 0 : ℤ) : ℝ) =
      hor ((ys.map (Int.cast : ℤ → ℝ)).headD 0) (ys.map (Int.cast : ℤ → ℝ)).tail p.l
    generalize p.l = l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.foldr_cons, hor_cons]
      push_cast
      rw [evZ_cast m ys.tail c, ih]
      cases ys <;> simp

/-! ### elementary lemmas on the list operations -/

section ListOps
variable {R : Type} [Coef R]

lemma padd_length : ∀ p q : List R, (padd p q).length = max p.length q.length
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, padd_length p q]

lemma mem_padd {P : R → Prop} (hadd : ∀ a b, P a → P b → P (Coef.add a b)) :
    ∀ p q : List R, (∀ c ∈ p, P c) → (∀ c ∈ q, P c) → ∀ c ∈ padd p q, P c
  | [], q, _, hq => by simpa [padd] using hq
  | a :: p, [], hp, _ => by simpa [padd] using hp
  | a :: p, b :: q, hp, hq => by
    intro c hc
    simp only [padd, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hadd _ _ (hp a (by simp)) (hq b (by simp))
    · exact mem_padd hadd p q (fun c h => hp c (by simp [h])) (fun c h => hq c (by simp [h])) c hc

end ListOps

end PC

namespace PC
open Coef

/-! ### domination -/

lemma dom_zero : ∀ m : ℕ, Dom m (Coef.zero : NL m) Coef.zero
  | 0 => by show |(0 : ℤ)| ≤ 0; simp
  | m + 1 => List.Forall₂.nil

lemma dom_ofInt : ∀ (m : ℕ) (z : ℤ), Dom m (Coef.ofInt z : NL m) (Coef.ofInt (z.natAbs : ℤ))
  | 0, z => by show |z| ≤ (z.natAbs : ℤ); simp
  | m + 1, z => List.Forall₂.cons (dom_ofInt m z) List.Forall₂.nil

lemma f2_mem_right {α β : Type} {Rl : α → β → Prop} : ∀ {l1 : List α} {l2 : List β},
    List.Forall₂ Rl l1 l2 → ∀ c ∈ l2, ∃ a ∈ l1, Rl a c
  | _, _, List.Forall₂.nil, c, hc => by simp at hc
  | a :: l1, b :: l2, List.Forall₂.cons hab h, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨a, by simp, hab⟩
    · obtain ⟨a', ha', h'⟩ := f2_mem_right h c hc'
      exact ⟨a', by simp [ha'], h'⟩

lemma f2_mem_left {α β : Type} {Rl : α → β → Prop} : ∀ {l1 : List α} {l2 : List β},
    List.Forall₂ Rl l1 l2 → ∀ a ∈ l1, ∃ c ∈ l2, Rl a c
  | _, _, List.Forall₂.nil, c, hc => by simp at hc
  | a :: l1, b :: l2, List.Forall₂.cons hab h, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨a', ha', h'⟩ := f2_mem_left h c hc'
      exact ⟨a', by simp [ha'], h'⟩

lemma dom_nonneg : ∀ (m : ℕ) (p q : NL m), Dom m p q → Leaves (fun c => 0 ≤ c) m q
  | 0, p, q, h => le_trans (abs_nonneg _) h
  | m + 1, p, q, h => by
    intro c hc
    obtain ⟨a, _, hac⟩ := f2_mem_right (show List.Forall₂ (Dom m) p.l q.l from h) c hc
    exact dom_nonneg m a c hac

lemma dom_add : ∀ (m : ℕ) (p p' q q' : NL m), Dom m p p' → Dom m q q' →
    Dom m (Coef.add p q) (Coef.add p' q')
  | 0, p, p', q, q', h1, h2 => by
    show |p.z + q.z| ≤ p'.z + q'.z
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  | m + 1, p, p', q, q', h1, h2 => by
    show List.Forall₂ (Dom m) (padd p.l q.l) (padd p'.l q'.l)
    have h1' : List.Forall₂ (Dom m) p.l p'.l := h1
    have h2' : List.Forall₂ (Dom m) q.l q'.l := h2
    generalize p.l = a at h1'; generalize p'.l = a' at h1'
    generalize q.l = b at h2'; generalize q'.l = b' at h2'
    induction h1' generalizing b b' with
    | nil => simpa [padd] using h2'
    | cons hx _ ih =>
      cases h2' with
      | nil => simp only [padd]; exact List.Forall₂.cons hx (by assumption)
      | cons hy h2'' => exact List.Forall₂.cons (dom_add m _ _ _ _ hx hy) (ih _ _ h2'')

lemma dom_neg : ∀ (m : ℕ) (p p' : NL m), Dom m p p' → Dom m (Coef.neg p) p'
  | 0, p, p', h => by show |-p.z| ≤ p'.z; rw [abs_neg]; exact h
  | m + 1, p, p', h => by
    show List.Forall₂ (Dom m) (p.l.map Coef.neg) p'.l
    have h' : List.Forall₂ (Dom m) p.l p'.l := h
    generalize p.l = a at h'; generalize p'.l = a' at h'
    induction h' with
    | nil => exact List.Forall₂.nil
    | cons hx _ ih => exact List.Forall₂.cons (dom_neg m _ _ hx) ih

lemma dom_mul : ∀ (m : ℕ) (p p' q q' : NL m), Dom m p p' → Dom m q q' →
    Dom m (Coef.mul p q) (Coef.mul p' q')
  | 0, p, p', q, q', h1, h2 => by
    show |p.z * q.z| ≤ p'.z * q'.z
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
  | m + 1, p, p', q, q', h1, h2 => by
    show List.Forall₂ (Dom m) (pmul p.l q.l) (pmul p'.l q'.l)
    have h1' : List.Forall₂ (Dom m) p.l p'.l := h1
    have h2' : List.Forall₂ (Dom m) q.l q'.l := h2
    generalize p.l = a at h1'; generalize p'.l = a' at h1'
    generalize q.l = b at h2'; generalize q'.l = b' at h2'
    induction h1' with
    | nil => exact List.Forall₂.nil
    | @cons x x' l l' hx _ ih =>
      have hs : List.Forall₂ (Dom m) (pscal x b) (pscal x' b') := by
        clear ih; induction h2' with
        | nil => exact List.Forall₂.nil
        | cons hy _ ih2 => exact List.Forall₂.cons (dom_mul m _ _ _ _ hx hy) ih2
      exact dom_add (m + 1) (pscal x b) (pscal x' b') (Coef.zero :: pmul l b) (Coef.zero :: pmul l' b') hs
        (List.Forall₂.cons (dom_zero m) ih)

lemma dom_self_of_nonneg : ∀ (m : ℕ) (p : NL m), Leaves (fun c => 0 ≤ c) m p → Dom m p p
  | 0, p, h => by show |p.z| ≤ p.z; exact le_of_eq (abs_of_nonneg h)
  | m + 1, p, h => by
    show List.Forall₂ (Dom m) p.l p.l
    have h' : ∀ c ∈ p.l, Leaves (fun c => 0 ≤ c) m c := h
    generalize p.l = a at h'
    induction a with
    | nil => exact List.Forall₂.nil
    | cons c l ih =>
      exact List.Forall₂.cons (dom_self_of_nonneg m c (h' c (by simp))) (ih (fun d hd => h' d (by simp [hd])))

lemma leaves_ofInt_nonneg : ∀ (m : ℕ) (z : ℤ), 0 ≤ z → Leaves (fun c => 0 ≤ c) m (Coef.ofInt z : NL m)
  | 0, z, h => h
  | m + 1, z, h => by
    intro c hc
    have hc' : c ∈ ([Coef.ofInt z] : List (NL m)) := hc
    have : c = Coef.ofInt z := by simpa using hc'
    rw [this]; exact leaves_ofInt_nonneg m z h

lemma leaves_zero_nonneg : ∀ (m : ℕ), Leaves (fun c => 0 ≤ c) m (Coef.zero : NL m)
  | 0 => le_refl (0 : ℤ)
  | m + 1 => by intro c hc; simp [NL.l] at hc; cases hc

lemma leaves_xv : ∀ (m i : ℕ), Leaves (fun c => 0 ≤ c) m (xv m i)
  | 0, _ => le_refl (0 : ℤ)
  | m + 1, 0 => by
    intro c hc
    simp only [xv, NL.l, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact leaves_zero_nonneg m
    · exact leaves_ofInt_nonneg m 1 (by norm_num)
  | m + 1, i + 1 => by
    intro c hc
    simp only [xv, NL.l, List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; exact leaves_xv m i

lemma dom_rpow (m : ℕ) (x x' : NL m) (h : Dom m x x') : ∀ k, Dom m (rpow x k) (rpow x' k)
  | 0 => by show Dom m (Coef.ofInt 1) (Coef.ofInt 1); simpa using dom_ofInt m 1
  | k + 1 => dom_mul m _ _ _ _ (dom_rpow m x x' h k) h

lemma dom_zp (m : ℕ) (Z Z' : ℕ → NL m) (hZ : ∀ i, Dom m (Z i) (Z' i)) :
    ∀ (k : ℕ) (D d : List ℕ), Dom m (zp Z k D d) (zp Z' k D d)
  | _, [], _ => by simpa [zp] using dom_ofInt m 1
  | k, D :: Ds, [] => dom_mul m _ _ _ _ (dom_rpow m _ _ (hZ k) D) (dom_zp m Z Z' hZ (k + 1) Ds [])
  | k, D :: Ds, d :: ds => dom_mul m _ _ _ _ (dom_rpow m _ _ (hZ k) (D - d)) (dom_zp m Z Z' hZ (k + 1) Ds ds)

lemma Ex.dg_ab (e : Ex) : e.ab.dg = e.dg := by
  induction e <;> simp [Ex.ab, Ex.dg, *]

lemma homP_ab_fst {R : Type} [Coef R] (U Z : ℕ → R) (e : Ex) : (homP U Z e.ab).1 = e.dg := by
  rw [homP_fst, Ex.dg_ab]

theorem dom_homP (m : ℕ) (U U' Z Z' : ℕ → NL m) (hU : ∀ i, Dom m (U i) (U' i)) (hZ : ∀ i, Dom m (Z i) (Z' i))
    (e : Ex) : Dom m (homP U Z e).2 (homP U' Z' e.ab).2 := by
  induction e with
  | c z => exact dom_ofInt m z
  | v i => exact hU i
  | add a b iha ihb =>
    simp only [homP, Ex.ab, homP_fst, Ex.dg_ab]
    exact dom_add m _ _ _ _ (dom_mul m _ _ _ _ iha (dom_zp m Z Z' hZ 0 _ _))
      (dom_mul m _ _ _ _ ihb (dom_zp m Z Z' hZ 0 _ _))
  | mul a b iha ihb => exact dom_mul m _ _ _ _ iha ihb
  | neg a iha => exact dom_neg m _ _ iha


/-! ### shape -/

def dsub : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | D :: Ds, [] => D :: dsub Ds []
  | D :: Ds, d :: ds => (D - d) :: dsub Ds ds

lemma dsub_nil : ∀ D : List ℕ, dsub D [] = D
  | [] => rfl
  | D :: Ds => by simp [dsub, dsub_nil Ds]

lemma psum_nil_left (l : List ℕ) : Ex.psum [] l = l := by cases l <;> rfl
lemma psum_nil_right (l : List ℕ) : Ex.psum l [] = l := by cases l <;> rfl

lemma psum_dsub : ∀ d D : List ℕ, DLe d D → Ex.psum d (dsub D d) = D
  | [], D, _ => by rw [psum_nil_left, dsub_nil]
  | _ :: _, [], h => absurd h (by simp [DLe])
  | d :: ds, D :: Ds, h => by
    obtain ⟨h1, h2⟩ := h
    simp only [dsub, Ex.psum, psum_dsub ds Ds h2]; congr 1; omega

lemma headD_psum : ∀ l m : List ℕ, (Ex.psum l m).headD 0 = l.headD 0 + m.headD 0
  | [], m => by simp [psum_nil_left]
  | a :: l, [] => by simp [Ex.psum]
  | a :: l, b :: m => by simp [Ex.psum]

lemma tail_psum : ∀ l m : List ℕ, (Ex.psum l m).tail = Ex.psum l.tail m.tail
  | [], m => by simp [psum_nil_left]
  | a :: l, [] => by simp [Ex.psum, psum_nil_right]
  | a :: l, b :: m => by simp [Ex.psum]

lemma dle_tail : ∀ D D' : List ℕ, DLe D D' → DLe D.tail D'.tail
  | [], _, _ => trivial
  | _ :: _, [], h => absurd h (by simp [DLe])
  | _ :: _, _ :: _, h => h.2

lemma dle_headD : ∀ D D' : List ℕ, DLe D D' → D.headD 0 ≤ D'.headD 0
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], h => absurd h (by simp [DLe])
  | _ :: _, _ :: _, h => h.1

lemma shape_mono : ∀ (m : ℕ) (D D' : List ℕ) (p : NL m), Shape m D p → DLe D D' → Shape m D' p
  | 0, _, _, _, _, _ => trivial
  | m + 1, D, D', p, h, hD => by
    refine ⟨le_trans h.1 (by have := dle_headD D D' hD; omega), fun c hc => ?_⟩
    exact shape_mono m D.tail D'.tail c (h.2 c hc) (dle_tail D D' hD)

lemma shape_ofInt : ∀ (m : ℕ) (D : List ℕ) (z : ℤ), Shape m D (Coef.ofInt z : NL m)
  | 0, _, _ => trivial
  | m + 1, D, z => by
    refine ⟨by show ([Coef.ofInt z] : List (NL m)).length ≤ _; simp, fun c hc => ?_⟩
    have hc' : c ∈ ([Coef.ofInt z] : List (NL m)) := hc
    have : c = Coef.ofInt z := by simpa using hc'
    rw [this]; exact shape_ofInt m D.tail z

lemma shape_zero : ∀ (m : ℕ) (D : List ℕ), Shape m D (Coef.zero : NL m)
  | 0, _ => trivial
  | m + 1, D => ⟨by show ([] : List (NL m)).length ≤ _; simp, fun c hc => by
      have hc' : c ∈ ([] : List (NL m)) := hc
      simp at hc'⟩

lemma shape_add : ∀ (m : ℕ) (D : List ℕ) (p q : NL m), Shape m D p → Shape m D q → Shape m D (Coef.add p q)
  | 0, _, _, _, _, _ => trivial
  | m + 1, D, p, q, hp, hq => by
    show (padd p.l q.l).length ≤ _ ∧ ∀ c ∈ padd p.l q.l, Shape m D.tail c
    refine ⟨by rw [padd_length]; exact max_le hp.1 hq.1, ?_⟩
    exact mem_padd (fun a b ha hb => shape_add m D.tail a b ha hb) p.l q.l hp.2 hq.2

lemma shape_neg : ∀ (m : ℕ) (D : List ℕ) (p : NL m), Shape m D p → Shape m D (Coef.neg p)
  | 0, _, _, _ => trivial
  | m + 1, D, p, hp => by
    show (p.l.map Coef.neg).length ≤ _ ∧ ∀ c ∈ p.l.map Coef.neg, Shape m D.tail c
    refine ⟨by simpa using hp.1, fun c hc => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact shape_neg m D.tail a (hp.2 a ha)

section PM
variable {R : Type} [Coef R]
lemma pmul_length : ∀ p q : List R, (pmul p q).length ≤ p.length + (q.length - 1)
  | [], q => by simp [pmul]
  | a :: p, q => by
    have ih := pmul_length p q
    simp only [pmul, padd_length, pscal, List.length_map, List.length_cons]
    apply max_le <;> omega

lemma mem_pmul {P : R → Prop} (hadd : ∀ a b, P a → P b → P (Coef.add a b)) (hz : P Coef.zero)
    (p q : List R) (hm : ∀ a ∈ p, ∀ b ∈ q, P (Coef.mul a b)) : ∀ c ∈ pmul p q, P c := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    simp only [pmul]
    apply mem_padd hadd
    · intro c hc; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc; exact hm a (by simp) b hb
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hz
      · exact ih (fun a' ha' b hb => hm a' (by simp [ha']) b hb) c hc
end PM

lemma shape_mul : ∀ (m : ℕ) (D E : List ℕ) (p q : NL m), Shape m D p → Shape m E q →
    Shape m (Ex.psum D E) (Coef.mul p q)
  | 0, _, _, _, _, _, _ => trivial
  | m + 1, D, E, p, q, hp, hq => by
    show (pmul p.l q.l).length ≤ _ ∧ ∀ c ∈ pmul p.l q.l, Shape m (Ex.psum D E).tail c
    rw [headD_psum, tail_psum]
    refine ⟨le_trans (pmul_length _ _) (by have := hp.1; have := hq.1; omega), ?_⟩
    exact mem_pmul (fun a b ha hb => shape_add m _ a b ha hb) (shape_zero m _) p.l q.l
      (fun a ha b hb => shape_mul m D.tail E.tail a b (hp.2 a ha) (hq.2 b hb))

lemma shape_xv : ∀ (m i : ℕ), Shape m (Ex.unitv i) (xv m i)
  | 0, _ => trivial
  | m + 1, 0 => by
    refine ⟨by show ([Coef.zero, Coef.ofInt 1] : List (NL m)).length ≤ _; simp [Ex.unitv], fun c hc => ?_⟩
    have hc' : c ∈ ([Coef.zero, Coef.ofInt 1] : List (NL m)) := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact shape_zero m _
    · exact shape_ofInt m _ 1
  | m + 1, i + 1 => by
    refine ⟨by show ([xv m i] : List (NL m)).length ≤ _; simp, fun c hc => ?_⟩
    have hc' : c ∈ ([xv m i] : List (NL m)) := hc
    have : c = xv m i := by simpa using hc'
    rw [this]; simpa [Ex.unitv, List.replicate_succ] using shape_xv m i

lemma psum_rep : ∀ (k a : ℕ) (w : List ℕ),
    Ex.psum (List.replicate k 0 ++ [a]) (List.replicate (k + 1) 0 ++ w) = List.replicate k 0 ++ (a :: w)
  | 0, a, w => by simp [Ex.psum, psum_nil_left]
  | k + 1, a, w => by
    have := psum_rep k a w
    simp only [List.replicate_succ, List.cons_append, Ex.psum] at this ⊢
    simp [this]

lemma psum_rep1 : ∀ (j k : ℕ),
    Ex.psum (List.replicate j 0 ++ [k]) (List.replicate j 0 ++ [1]) = List.replicate j 0 ++ [k + 1]
  | 0, k => by simp [Ex.psum, psum_nil_left]
  | j + 1, k => by
    have := psum_rep1 j k
    simp only [List.replicate_succ, List.cons_append, Ex.psum] at this ⊢
    simp [this]

lemma shape_rpow (m j : ℕ) (x : NL m) (hx : Shape m (Ex.unitv j) x) :
    ∀ k, Shape m (List.replicate j 0 ++ [k]) (rpow x k)
  | 0 => shape_ofInt m _ 1
  | k + 1 => by
    have := shape_mul m _ _ _ _ (shape_rpow m j x hx k) hx
    rw [Ex.unitv, psum_rep1] at this
    exact this

lemma shape_zp (m : ℕ) (Z : ℕ → NL m) (hZ : ∀ j, Shape m (Ex.unitv j) (Z j)) :
    ∀ (k : ℕ) (D d : List ℕ), Shape m (List.replicate k 0 ++ dsub D d) (zp Z k D d)
  | _, [], _ => shape_ofInt m _ 1
  | k, D :: Ds, [] => by
    have := shape_mul m _ _ _ _ (shape_rpow m k (Z k) (hZ k) D) (shape_zp m Z hZ (k + 1) Ds [])
    simp only [psum_rep] at this
    show Shape m _ (Coef.mul (rpow (Z k) D) (zp Z (k + 1) Ds []))
    simpa [dsub] using this
  | k, D :: Ds, d :: ds => by
    have := shape_mul m _ _ _ _ (shape_rpow m k (Z k) (hZ k) (D - d)) (shape_zp m Z hZ (k + 1) Ds ds)
    simp only [psum_rep] at this
    show Shape m _ (Coef.mul (rpow (Z k) (D - d)) (zp Z (k + 1) Ds ds))
    simpa [dsub] using this

theorem shape_homP (m : ℕ) (U Z : ℕ → NL m) (hU : ∀ j, Shape m (Ex.unitv j) (U j))
    (hZ : ∀ j, Shape m (Ex.unitv j) (Z j)) (e : Ex) : Shape m e.dg (homP U Z e).2 := by
  induction e with
  | c z => exact shape_ofInt m _ z
  | v i => exact hU i
  | add a b iha ihb =>
    simp only [homP, homP_fst, Ex.dg]
    have h1 := shape_mul m _ _ _ _ iha (shape_zp m Z hZ 0 (Ex.pmax a.dg b.dg) a.dg)
    have h2 := shape_mul m _ _ _ _ ihb (shape_zp m Z hZ 0 (Ex.pmax a.dg b.dg) b.dg)
    simp only [List.replicate_zero, List.nil_append] at h1 h2
    rw [psum_dsub _ _ (dle_pmax_left _ _)] at h1
    rw [psum_dsub _ _ (dle_pmax_right _ _)] at h2
    exact shape_add m _ _ _ h1 h2
  | mul a b iha ihb => exact shape_mul m _ _ _ _ iha ihb
  | neg a iha => exact shape_neg m _ _ iha


/-! ### base-`B` digits -/

/-- all `L` base-`B` digits of `K` are `< B/2` (and `K < B^L`) -/
def SD (B L K : ℕ) : Prop := K < B ^ L ∧ ∀ t < L, 2 * (K / B ^ t % B) < B

def Lp : List ℕ → ℕ
  | [] => 1
  | d :: D => (d + 1) * Lp D

def pts (B : ℕ) : List ℕ → List ℤ
  | [] => []
  | _ :: D => ((B : ℤ) ^ Lp D) :: pts B D

lemma sd_split {B : ℕ} (hB : 2 ≤ B) (S T K : ℕ) (h : SD B (S + T) K) :
    SD B S (K % B ^ S) ∧ SD B T (K / B ^ S) := by
  have hBp : 0 < B := by omega
  obtain ⟨hK, hd⟩ := h
  refine ⟨⟨Nat.mod_lt _ (by positivity), fun t ht => ?_⟩, ⟨?_, fun t ht => ?_⟩⟩
  · have key : K % B ^ S / B ^ t % B = K / B ^ t % B := by
      have hS : B ^ S = B ^ t * (B * B ^ (S - t - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      conv_rhs => rw [← Nat.mod_add_div K (B ^ S)]
      rw [hS, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_assoc B, Nat.add_mul_mod_self_left]
    rw [key]; exact hd t (by omega)
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hK
  · rw [Nat.div_div_eq_div_mul, ← pow_add]; exact hd (S + t) (by omega)

lemma sd_bound {B : ℕ} (hB : 2 ≤ B) : ∀ (L E : ℕ), SD B L E → 2 * E + 1 ≤ B ^ L
  | 0, E, h => by have := h.1; simp at this; subst this; simp
  | L + 1, E, h => by
    have h' : SD B (1 + L) E := by rwa [add_comm]
    obtain ⟨h0, h1⟩ := sd_split hB 1 L E h'
    have ih := sd_bound hB L _ h1
    have hd := h0.2 0 (by norm_num)
    simp only [pow_one, pow_zero, Nat.div_one] at hd ih
    have hmod : E % B % B = E % B := Nat.mod_mod E B
    rw [hmod] at hd
    have hE := Nat.mod_add_div E B
    rw [pow_succ]
    nlinarith

lemma foldr_bound (C : ℤ) (hC : 1 ≤ C) : ∀ (l : List ℤ) (n : ℕ), l.length ≤ n → (∀ x ∈ l, 2 * |x| + 1 ≤ C) →
    2 * |l.foldr (fun x acc => x + C * acc) 0| + 1 ≤ C ^ n
  | [], n, _, _ => by simp; exact one_le_pow₀ hC
  | x :: l, 0, h, _ => by simp at h
  | x :: l, n + 1, h, hx => by
    have ih := foldr_bound C hC l n (by simpa using h) (fun y hy => hx y (by simp [hy]))
    have h1 := hx x (by simp)
    simp only [List.foldr_cons]
    have : |x + C * l.foldr (fun x acc => x + C * acc) 0| ≤ |x| + C * |l.foldr (fun x acc => x + C * acc) 0| := by
      calc _ ≤ |x| + |C * l.foldr (fun x acc => x + C * acc) 0| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos (show (0 : ℤ) < C by linarith)]
    rw [pow_succ]
    nlinarith [abs_nonneg (l.foldr (fun x acc => x + C * acc) 0)]

lemma evZ_bound {B : ℕ} (hB : 2 ≤ B) : ∀ (m : ℕ) (D : List ℕ) (p : NL m), D.length = m → Shape m D p →
    Leaves (fun c => 2 * |c| < (B : ℤ)) m p → 2 * |evZ m (pts B D) p| + 1 ≤ (B : ℤ) ^ Lp D
  | 0, D, p, hD, _, hl => by
    have : D = [] := List.length_eq_zero_iff.mp hD
    subst this; simp only [Lp, pow_one, evZ]; have : 2 * |p.z| < B := hl; omega
  | m + 1, D, p, hD, hs, hl => by
    obtain ⟨d, D', rfl⟩ : ∃ d D', D = d :: D' := by
      cases D with
      | nil => simp at hD
      | cons d D' => exact ⟨d, D', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hD
    have hC : (1 : ℤ) ≤ (B : ℤ) ^ Lp D' := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
    show 2 * |p.l.foldr (fun c acc => evZ m (pts B (d :: D')).tail c + (pts B (d :: D')).headD 0 * acc) 0| + 1 ≤ _
    simp only [pts, List.tail_cons, List.headD_cons]
    have hmap : p.l.foldr (fun c acc => evZ m (pts B D') c + (B : ℤ) ^ Lp D' * acc) 0 =
        (p.l.map (evZ m (pts B D'))).foldr (fun x acc => x + (B : ℤ) ^ Lp D' * acc) 0 := by
      rw [List.foldr_map]
    rw [hmap, Lp, pow_mul']
    apply foldr_bound _ hC _ _ (by simpa using hs.1)
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact evZ_bound hB m D' c hD (hs.2 c hc) (hl c hc)

lemma digit_eq {C x E : ℤ} {X Y : ℤ} (hx : 2 * |x| + 1 ≤ C) (hE0 : 0 ≤ E) (hE : 2 * E + 1 ≤ C)
    (h : x + C * X = E + C * Y) : x = E ∧ X = Y := by
  have hC : 0 < C := by have := abs_nonneg x; linarith
  have hXY : X = Y := by
    by_contra hne
    have h1 : 1 ≤ |X - Y| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have h2 : E - x = C * (X - Y) := by linarith
    have h3 : |E - x| = C * |X - Y| := by rw [h2, abs_mul, abs_of_pos hC]
    have h4 : |E - x| ≤ |E| + |x| := abs_sub _ _
    rw [abs_of_nonneg hE0] at h4
    nlinarith
  subst hXY; exact ⟨by linarith, rfl⟩

lemma level_digits {B : ℕ} (hB : 2 ≤ B) (S : ℕ) : ∀ (xs : List ℤ) (n K : ℕ), xs.length ≤ n →
    (∀ x ∈ xs, 2 * |x| + 1 ≤ (B : ℤ) ^ S) →
    xs.foldr (fun x acc => x + (B : ℤ) ^ S * acc) 0 = K → SD B (S * n) K →
    ∀ x ∈ xs, ∃ E : ℕ, SD B S E ∧ x = E
  | [], _, _, _, _, _, _ => by simp
  | x :: xs, 0, _, h, _, _, _ => by simp at h
  | x :: xs, n + 1, K, hlen, hx, hK, hsd => by
    have hsd' : SD B (S + S * n) K := by rwa [mul_add, mul_one, add_comm] at hsd
    obtain ⟨h0, h1⟩ := sd_split hB S (S * n) K hsd'
    simp only [List.foldr_cons] at hK
    have hdiv := Nat.mod_add_div K (B ^ S)
    have hE := sd_bound hB S _ h0
    obtain ⟨hxE, hXY⟩ := digit_eq (C := (B : ℤ) ^ S) (x := x) (E := ((K % B ^ S : ℕ) : ℤ))
      (X := xs.foldr (fun x acc => x + (B : ℤ) ^ S * acc) 0) (Y := ((K / B ^ S : ℕ) : ℤ))
      (hx x (by simp)) (by positivity) (by exact_mod_cast hE)
      (by rw [hK]; push_cast; exact_mod_cast hdiv.symm)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, h0, hxE⟩
    · exact level_digits hB S xs n _ (by simpa using hlen) (fun z hz => hx z (by simp [hz])) hXY h1 y hy

theorem kron_nonneg {B : ℕ} (hB : 2 ≤ B) : ∀ (m : ℕ) (D : List ℕ) (p : NL m) (K : ℕ), D.length = m →
    Shape m D p → Leaves (fun c => 2 * |c| < (B : ℤ)) m p → evZ m (pts B D) p = K → SD B (Lp D) K →
    Leaves (fun c => 0 ≤ c) m p
  | 0, D, p, K, hD, _, _, hK, hsd => by
    have : D = [] := List.length_eq_zero_iff.mp hD
    subst this
    show 0 ≤ p.z
    have : evZ 0 (pts B []) p = p.z := rfl
    rw [this] at hK; rw [hK]; positivity
  | m + 1, D, p, K, hD, hs, hl, hK, hsd => by
    obtain ⟨d, D', rfl⟩ : ∃ d D', D = d :: D' := by
      cases D with
      | nil => simp at hD
      | cons d D' => exact ⟨d, D', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hD
    have hK' : (p.l.map (evZ m (pts B D'))).foldr (fun x acc => x + (B : ℤ) ^ Lp D' * acc) 0 = K := by
      rw [List.foldr_map]; exact hK
    have hsd' : SD B (Lp D' * (d + 1)) K := by rwa [Lp, mul_comm] at hsd
    have hdig := level_digits hB (Lp D') _ (d + 1) K (by simpa using hs.1)
      (fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact evZ_bound hB m D' c hD (hs.2 c hc) (hl c hc)) hK' hsd'
    intro c hc
    obtain ⟨E, hE, hcE⟩ := hdig _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact kron_nonneg hB m D' c E hD (hs.2 c hc) (hl c hc) hcE hE


/-! ### evaluation facts -/

lemma ev_nonneg_leaves : ∀ (m : ℕ) (p : NL m) (ys : List ℝ), Leaves (fun c => 0 ≤ c) m p →
    (∀ y ∈ ys, 0 ≤ y) → 0 ≤ ev ys p
  | 0, p, _, h, _ => by show (0 : ℝ) ≤ (p.z : ℝ); exact_mod_cast h
  | m + 1, p, ys, h, hy => by
    show 0 ≤ hor (ys.headD 0) ys.tail p.l
    apply hor_nonneg
    · cases ys with
      | nil => simp
      | cons y ys => simpa using hy y (by simp)
    · intro c hc
      exact ev_nonneg_leaves m c ys.tail (h c hc) (fun y hy' => hy y (List.mem_of_mem_tail hy'))

lemma evZ_nonneg : ∀ (m : ℕ) (p : NL m) (ys : List ℤ), Leaves (fun c => 0 ≤ c) m p → (∀ y ∈ ys, 0 ≤ y) →
    0 ≤ evZ m ys p := by
  intro m p ys h hy
  have := ev_nonneg_leaves m p (ys.map (Int.cast : ℤ → ℝ)) h (by
    intro y hy'; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'; exact_mod_cast hy z hz)
  rw [← evZ_cast] at this; exact_mod_cast this

lemma foldr_nonneg {α : Type} (l : List α) (f : α → ℤ) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ l.foldr (fun c acc => f c + acc) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    have := h a (by simp); have := ih (fun x hx => h x (by simp [hx])); linarith

lemma leaves_mono (P Q : ℤ → Prop) : ∀ (m : ℕ) (p : NL m), Leaves P m p → (∀ z, P z → Q z) → Leaves Q m p
  | 0, p, h, hPQ => hPQ _ h
  | m + 1, p, h, hPQ => fun c hc => leaves_mono P Q m c (h c hc) hPQ

lemma leaf_le_total : ∀ (m : ℕ) (q : NL m), Leaves (fun c => 0 ≤ c) m q →
    Leaves (fun c => c ≤ evZ m (List.replicate m 1) q) m q
  | 0, q, _ => le_refl q.z
  | m + 1, q, h => by
    intro c hc
    have hc' := leaf_le_total m c (h c hc)
    have key : evZ m (List.replicate m 1) c ≤ evZ (m + 1) (List.replicate (m + 1) 1) q := by
      show _ ≤ q.l.foldr (fun c acc => evZ m (List.replicate (m + 1) 1).tail c +
        (List.replicate (m + 1) 1).headD 0 * acc) 0
      simp only [List.replicate_succ, List.tail_cons, List.headD_cons, one_mul]
      have hq : ∀ d ∈ q.l, Leaves (fun c => 0 ≤ c) m d := h
      generalize q.l = l at hc hq
      induction l with
      | nil => simp at hc
      | cons d l ih =>
        simp only [List.foldr_cons]
        have h0 : 0 ≤ evZ m (List.replicate m 1) d := evZ_nonneg m d _ (hq d (by simp)) (by simp)
        have hrest : 0 ≤ l.foldr (fun c acc => evZ m (List.replicate m 1) c + acc) 0 :=
          foldr_nonneg l _ (fun x hx => evZ_nonneg m x _ (hq x (by simp [hx])) (by simp))
        rcases List.mem_cons.mp hc with rfl | hc
        · linarith
        · have := ih hc (fun d hd => hq d (by simp [hd])); linarith
    exact leaves_mono _ _ m c hc' (fun z hz => le_trans hz key)


/-! ### congruence and continuity-at-endpoints -/

lemma length_pmax : ∀ l m : List ℕ, (Ex.pmax l m).length = max l.length m.length
  | [], m => by simp [Ex.pmax]
  | a :: l, [] => by simp [Ex.pmax]
  | a :: l, b :: m => by simp [Ex.pmax, length_pmax l m]

lemma length_psum : ∀ l m : List ℕ, (Ex.psum l m).length = max l.length m.length
  | [], m => by simp [psum_nil_left]
  | a :: l, [] => by simp [Ex.psum]
  | a :: l, b :: m => by simp [Ex.psum, length_psum l m]

lemma eval_congr (ρ ρ' : ℕ → ℝ) : ∀ e : Ex, (∀ i < e.dg.length, ρ i = ρ' i) → e.eval ρ = e.eval ρ'
  | .c _, _ => rfl
  | .v i, h => h i (by simp [Ex.dg, Ex.unitv])
  | .add a b, h => by
    simp only [Ex.eval]
    rw [eval_congr ρ ρ' a (fun i hi => h i (by simp [Ex.dg, length_pmax]; omega)),
      eval_congr ρ ρ' b (fun i hi => h i (by simp [Ex.dg, length_pmax]; omega))]
  | .mul a b, h => by
    simp only [Ex.eval]
    rw [eval_congr ρ ρ' a (fun i hi => h i (by simp [Ex.dg, length_psum]; omega)),
      eval_congr ρ ρ' b (fun i hi => h i (by simp [Ex.dg, length_psum]; omega))]
  | .neg a, h => by simp only [Ex.eval]; rw [eval_congr ρ ρ' a h]

lemma zp_congr {R : Type} [Coef R] (Z Z' : ℕ → R) : ∀ (k : ℕ) (D d : List ℕ),
    (∀ j < D.length, Z (k + j) = Z' (k + j)) → zp Z k D d = zp Z' k D d
  | _, [], _, _ => rfl
  | k, D :: Ds, [], h => by
    simp only [zp]
    rw [show Z k = Z' k from h 0 (by simp),
      zp_congr Z Z' (k + 1) Ds [] (fun j hj => by
        have := h (j + 1) (by simp; omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this)]
  | k, D :: Ds, d :: ds, h => by
    simp only [zp]
    rw [show Z k = Z' k from h 0 (by simp),
      zp_congr Z Z' (k + 1) Ds ds (fun j hj => by
        have := h (j + 1) (by simp; omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this)]

lemma homP_congr {R : Type} [Coef R] (U U' Z Z' : ℕ → R) : ∀ e : Ex,
    (∀ i < e.dg.length, U i = U' i ∧ Z i = Z' i) → (homP U Z e).2 = (homP U' Z' e).2
  | .c _, _ => rfl
  | .v i, h => (h i (by simp [Ex.dg, Ex.unitv])).1
  | .add a b, h => by
    have ha := homP_congr U U' Z Z' a (fun i hi => h i (by simp [Ex.dg, length_pmax]; omega))
    have hb := homP_congr U U' Z Z' b (fun i hi => h i (by simp [Ex.dg, length_pmax]; omega))
    simp only [homP, homP_fst, ha, hb]
    rw [zp_congr Z Z' 0 _ a.dg (fun j hj => by
          simpa using (h j (by simpa [Ex.dg, length_pmax] using hj)).2),
        zp_congr Z Z' 0 _ b.dg (fun j hj => by
          simpa using (h j (by simpa [Ex.dg, length_pmax] using hj)).2)]
  | .mul a b, h => by
    have ha := homP_congr U U' Z Z' a (fun i hi => h i (by simp [Ex.dg, length_psum]; omega))
    have hb := homP_congr U U' Z Z' b (fun i hi => h i (by simp [Ex.dg, length_psum]; omega))
    simp only [homP, ha, hb]
  | .neg a, h => by
    have ha := homP_congr U U' Z Z' a h
    simp only [homP, ha]

lemma eval_affine (α β : ℕ → ℝ) : ∀ e : Ex, ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    |e.eval (fun i => α i + t * β i) - e.eval α| ≤ L * t
  | .c _ => ⟨0, le_rfl, fun t _ _ => by simp [Ex.eval]⟩
  | .v i => ⟨|β i|, abs_nonneg _, fun t ht _ => by
      simp only [Ex.eval, add_sub_cancel_left, abs_mul, abs_of_nonneg ht]; linarith⟩
  | .add a b => by
    obtain ⟨La, hLa, ha⟩ := eval_affine α β a
    obtain ⟨Lb, hLb, hb⟩ := eval_affine α β b
    refine ⟨La + Lb, by linarith, fun t ht ht1 => ?_⟩
    simp only [Ex.eval]
    set A := a.eval (fun i => α i + t * β i)
    set Bt := b.eval (fun i => α i + t * β i)
    calc _ = |(A - a.eval α) + (Bt - b.eval α)| := by rw [show A + Bt - (a.eval α + b.eval α) = (A - a.eval α) + (Bt - b.eval α) by ring]
      _ ≤ _ := abs_add_le _ _
      _ ≤ La * t + Lb * t := add_le_add (ha t ht ht1) (hb t ht ht1)
      _ = _ := by ring
  | .neg a => by
    obtain ⟨La, hLa, ha⟩ := eval_affine α β a
    refine ⟨La, hLa, fun t ht ht1 => ?_⟩
    simp only [Ex.eval]
    rw [show -a.eval (fun i => α i + t * β i) - -a.eval α = -(a.eval (fun i => α i + t * β i) - a.eval α) by ring,
      abs_neg]
    exact ha t ht ht1
  | .mul a b => by
    obtain ⟨La, hLa, ha⟩ := eval_affine α β a
    obtain ⟨Lb, hLb, hb⟩ := eval_affine α β b
    refine ⟨(|a.eval α| + La) * Lb + |b.eval α| * La, by positivity, fun t ht ht1 => ?_⟩
    simp only [Ex.eval]
    set A := a.eval (fun i => α i + t * β i)
    set A0 := a.eval α
    set Bt := b.eval (fun i => α i + t * β i)
    set B0 := b.eval α
    have h1 := ha t ht ht1
    have h2 := hb t ht ht1
    have hA : |A| ≤ |A0| + La := by
      have : |A| ≤ |A0| + |A - A0| := by
        calc |A| = |A0 + (A - A0)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      nlinarith
    calc |A * Bt - A0 * B0| = |A * (Bt - B0) + B0 * (A - A0)| := by ring_nf
      _ ≤ |A * (Bt - B0)| + |B0 * (A - A0)| := abs_add_le _ _
      _ = |A| * |Bt - B0| + |B0| * |A - A0| := by rw [abs_mul, abs_mul]
      _ ≤ (|A0| + La) * (Lb * t) + |B0| * (La * t) := by
          apply add_le_add
          · exact mul_le_mul hA h2 (abs_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring

lemma nonneg_at_zero (g : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hg : ∀ t, 0 ≤ t → t ≤ 1 → |g t - g 0| ≤ L * t)
    (hpos : ∀ t, 0 < t → t ≤ 1 → 0 ≤ g t) : 0 ≤ g 0 := by
  by_contra hneg; push_neg at hneg
  set t := min 1 (-g 0 / (2 * (L + 1)))
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htd : t ≤ -g 0 / (2 * (L + 1)) := min_le_right _ _
  have h1 := hg t ht0.le ht1
  have h2 := hpos t ht0 ht1
  have h3 : g t ≤ g 0 + L * t := by have := le_abs_self (g t - g 0); linarith
  have h4 : L * t ≤ (L + 1) * t := by nlinarith
  have h5 : (L + 1) * t ≤ -g 0 / 2 := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * (L + 1))] at htd
    nlinarith
  linarith

/-! ### digit check -/

lemma sd_join {B : ℕ} (hB : 2 ≤ B) (S T K : ℕ) (h1 : SD B S (K % B ^ S)) (h2 : SD B T (K / B ^ S)) :
    SD B (S + T) K := by
  have hBp : 0 < B := by omega
  refine ⟨?_, fun t ht => ?_⟩
  · have hK := Nat.mod_add_div K (B ^ S)
    have hlt1 : K % B ^ S < B ^ S := h1.1
    have hlt2 : K / B ^ S < B ^ T := h2.1
    have : K / B ^ S + 1 ≤ B ^ T := hlt2
    rw [pow_add]
    calc K = K % B ^ S + B ^ S * (K / B ^ S) := hK.symm
      _ < B ^ S + B ^ S * (K / B ^ S) := by omega
      _ = B ^ S * (K / B ^ S + 1) := by ring
      _ ≤ B ^ S * B ^ T := Nat.mul_le_mul_left _ this
  · by_cases hts : t < S
    · have key : K % B ^ S / B ^ t % B = K / B ^ t % B := by
        have hS : B ^ S = B ^ t * (B * B ^ (S - t - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        conv_rhs => rw [← Nat.mod_add_div K (B ^ S)]
        rw [hS, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_assoc B, Nat.add_mul_mod_self_left]
      rw [← key]; exact h1.2 t hts
    · have := h2.2 (t - S) (by omega)
      rw [Nat.div_div_eq_div_mul, ← pow_add, show S + (t - S) = t by omega] at this
      exact this

def smallDigits (w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, K, L => decide (L = 1) && decide (K < 2 ^ (w - 1))
  | f + 1, K, L =>
    if L ≤ 1 then decide (L = 1) && decide (K < 2 ^ (w - 1))
    else smallDigits w f (K % 2 ^ (w * (L / 2))) (L / 2) && smallDigits w f (K / 2 ^ (w * (L / 2))) (L - L / 2)

lemma sd_one {w K : ℕ} (hw : 1 ≤ w) (h : K < 2 ^ (w - 1)) : SD (2 ^ w) 1 K := by
  have hw' : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  refine ⟨by rw [pow_one, hw']; omega, fun t ht => ?_⟩
  have : t = 0 := by omega
  subst this
  rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by rw [hw']; omega)]
  rw [hw']; omega

lemma smallDigits_sound {w : ℕ} (hw : 1 ≤ w) : ∀ (f K L : ℕ), smallDigits w f K L = true → SD (2 ^ w) L K
  | 0, K, L, h => by
    simp only [smallDigits, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]; exact sd_one hw h.2
  | f + 1, K, L, h => by
    have h2w : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    unfold smallDigits at h
    split_ifs at h with hL
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]; exact sd_one hw h.2
    · simp only [Bool.and_eq_true] at h
      have e1 := smallDigits_sound hw f _ _ h.1
      have e2 := smallDigits_sound hw f _ _ h.2
      rw [pow_mul] at e1 e2
      have := sd_join h2w (L / 2) (L - L / 2) K e1 e2
      rwa [show L / 2 + (L - L / 2) = L by omega] at this


/-! ### the Kronecker box check and its soundness -/

@[simp] lemma ev_intE (xs : List ℝ) (z : ℤ) : Coef.ev xs z = (z : ℝ) := rfl

def gb (bx : List Bx) (i : ℕ) : Bx := bx.getD i ⟨0, 1, 1, 0⟩

def kcheck (bx : List Bx) (e : Ex) : Bool :=
  let m := bx.length
  let D0 := e.dg
  let Dm := D0 ++ List.replicate (m - D0.length) 0
  let M := (homP (R := ℤ) (fun i => (((gb bx i).a.natAbs : ℤ) + ((gb bx i).b.natAbs : ℤ)))
    (fun i => ((gb bx i).q.natAbs : ℤ) * 2) e.ab).2
  let w := Nat.log2 M.toNat + 3
  let Ys := pts (2 ^ w) Dm
  let K := (homP (R := ℤ) (fun i => (gb bx i).a + (gb bx i).b * Ys.getD i 0)
    (fun i => (gb bx i).q * (1 + Ys.getD i 0)) e).2
  decide (D0.length ≤ m) && bx.all (fun B => decide (0 < B.q) && decide (B.a < B.b)) && decide (0 ≤ K) &&
    smallDigits w (Nat.log2 (Lp Dm) + 2) K.toNat (Lp Dm)

lemma dom_leaves : ∀ (m : ℕ) (p q : NL m) (T : ℤ), Dom m p q → Leaves (fun c => c ≤ T) m q →
    Leaves (fun c => |c| ≤ T) m p
  | 0, p, q, T, h, hq => le_trans h hq
  | m + 1, p, q, T, h, hq => by
    intro c hc
    obtain ⟨d, hd, hcd⟩ := f2_mem_left (show List.Forall₂ (Dom m) p.l q.l from h) c hc
    exact dom_leaves m c d T hcd (hq d hd)

lemma getD_map_cast : ∀ (l : List ℤ) (i : ℕ), (l.map (Int.cast : ℤ → ℝ)).getD i 0 = ((l.getD i 0 : ℤ) : ℝ)
  | [], i => by simp
  | a :: l, 0 => by simp
  | a :: l, i + 1 => by
    rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]; exact getD_map_cast l i

lemma length_pts (B : ℕ) : ∀ D : List ℕ, (pts B D).length = D.length
  | [] => rfl
  | _ :: D => by simp [pts, length_pts B D]

lemma dle_append : ∀ (l : List ℕ) (k : ℕ), DLe l (l ++ List.replicate k 0)
  | [], _ => trivial
  | a :: l, k => ⟨le_rfl, dle_append l k⟩

lemma zall_pos (Z : ℕ → ℝ) (hZ : ∀ i, 0 < Z i) : ∀ (k : ℕ) (D : List ℕ), 0 < zall Z k D
  | _, [] => by simp [zall]
  | k, D :: Ds => by simp only [zall]; exact mul_pos (pow_pos (hZ k) _) (zall_pos Z hZ (k + 1) Ds)

lemma inBox_getD : ∀ (bx : List Bx) (xs : List ℝ), InBox bx xs → ∀ i < bx.length,
    ((gb bx i).a : ℝ) / (gb bx i).q ≤ xs.getD i 0 ∧ xs.getD i 0 ≤ ((gb bx i).b : ℝ) / (gb bx i).q
  | [], _, _, i, hi => absurd hi (by simp)
  | B :: bx, [], h, _, _ => absurd h (by simp [InBox])
  | B :: bx, x :: xs, h, 0, _ => by simpa [gb, InBox] using h.1
  | B :: bx, x :: xs, h, i + 1, hi => by
    have := inBox_getD bx xs h.2 i (by simpa using hi)
    simpa [gb] using this

/-- `ev` of the abstract box polynomials -/
lemma ev_Ua (m : ℕ) (xs : List ℝ) (hl : xs.length = m) (a b : ℤ) (i : ℕ) (hi : i < m) :
    ev xs (Coef.add (Coef.ofInt a) (Coef.mul (Coef.ofInt b) (xv m i)) : NL m) = a + b * xs.getD i 0 := by
  simp [ev_xv m i xs hi hl]

lemma ev_Za (m : ℕ) (xs : List ℝ) (hl : xs.length = m) (q : ℤ) (i : ℕ) (hi : i < m) :
    ev xs (Coef.mul (Coef.ofInt q) (Coef.add (Coef.ofInt 1) (xv m i)) : NL m) = q * (1 + xs.getD i 0) := by
  simp [ev_xv m i xs hi hl]

theorem kcheck_sound (bx : List Bx) (e : Ex) (h : kcheck bx e = true) (xs : List ℝ)
    (hlen : xs.length = bx.length) (hB : InBox bx xs) : 0 ≤ e.eval (fun i => xs.getD i 0) := by
  unfold kcheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hD0, hbx⟩, hK0⟩, hsd⟩ := h
  set m := bx.length with hm
  set Dm := e.dg ++ List.replicate (m - e.dg.length) 0 with hDm
  have hDmlen : Dm.length = m := by simp [hDm]; omega
  -- box facts
  have hq : ∀ i < m, 0 < (gb bx i).q ∧ (gb bx i).a < (gb bx i).b := by
    intro i hi
    have hmem : gb bx i ∈ bx := by
      simp only [gb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    simpa using hbx _ hmem
  -- abstract polynomials
  let Ua : ℕ → NL m := fun i => Coef.add (Coef.ofInt (gb bx i).a) (Coef.mul (Coef.ofInt (gb bx i).b) (xv m i))
  let Za : ℕ → NL m := fun i => Coef.mul (Coef.ofInt (gb bx i).q) (Coef.add (Coef.ofInt 1) (xv m i))
  let Ut : ℕ → NL m := fun i =>
    Coef.add (Coef.ofInt ((gb bx i).a.natAbs : ℤ)) (Coef.mul (Coef.ofInt ((gb bx i).b.natAbs : ℤ)) (xv m i))
  let Zt : ℕ → NL m := fun i =>
    Coef.mul (Coef.ofInt ((gb bx i).q.natAbs : ℤ)) (Coef.add (Coef.ofInt 1) (xv m i))
  set G := (homP Ua Za e).2 with hG
  set Gt := (homP Ut Zt e.ab).2 with hGt
  have hxv : ∀ i, Dom m (xv m i) (xv m i) := fun i => dom_self_of_nonneg m (xv m i) (leaves_xv m i)
  have hone : Dom m (Coef.ofInt 1 : NL m) (Coef.ofInt 1) := by simpa using dom_ofInt m 1
  have hdom : Dom m G Gt := dom_homP m Ua Ut Za Zt
    (fun i => dom_add m _ _ _ _ (dom_ofInt m _) (dom_mul m _ _ _ _ (dom_ofInt m _) (hxv i)))
    (fun i => dom_mul m _ _ _ _ (dom_ofInt m _) (dom_add m _ _ _ _ hone (hxv i))) e
  have hGt0 := dom_nonneg m G Gt hdom
  have hshU : ∀ j, Shape m (Ex.unitv j) (Ua j) := fun j => by
    have h1 := shape_mul m [] _ _ _ (shape_ofInt m [] (gb bx j).b) (shape_xv m j)
    rw [psum_nil_left] at h1
    exact shape_add m _ _ _ (shape_ofInt m (Ex.unitv j) (gb bx j).a) h1
  have hshZ : ∀ j, Shape m (Ex.unitv j) (Za j) := fun j => by
    have h1 := shape_add m _ _ _ (shape_ofInt m (Ex.unitv j) 1) (shape_xv m j)
    have := shape_mul m [] _ _ _ (shape_ofInt m [] (gb bx j).q) h1
    rwa [psum_nil_left] at this
  have hshape : Shape m Dm G := shape_mono m _ _ G (shape_homP m Ua Za hshU hshZ e) (dle_append _ _)
  -- the majorant equals the kernel's M
  set M := (homP (R := ℤ) (fun i => (((gb bx i).a.natAbs : ℤ) + ((gb bx i).b.natAbs : ℤ)))
    (fun i => ((gb bx i).q.natAbs : ℤ) * 2) e.ab).2 with hM
  have hones : (List.replicate m (1 : ℤ)).map (Int.cast : ℤ → ℝ) = List.replicate m (1 : ℝ) := by simp
  have hMeq : evZ m (List.replicate m 1) Gt = M := by
    have h1 := evZ_cast m (List.replicate m 1) Gt
    rw [hones, hGt, ev_homP] at h1
    have h2 : ((M : ℤ) : ℝ) = (homP (R := ℝ) (fun i => (((gb bx i).a.natAbs : ℤ) + ((gb bx i).b.natAbs : ℤ) : ℝ))
        (fun i => (((gb bx i).q.natAbs : ℤ) * 2 : ℝ)) e.ab).2 := by
      have := ev_homP (R := ℤ) [] (fun i => (((gb bx i).a.natAbs : ℤ) + ((gb bx i).b.natAbs : ℤ)))
        (fun i => ((gb bx i).q.natAbs : ℤ) * 2) e.ab
      rw [hM]; simpa using this
    have h3 : (homP (R := ℝ) (fun i => ev (List.replicate m (1 : ℝ)) (Ut i))
        (fun i => ev (List.replicate m (1 : ℝ)) (Zt i)) e.ab).2 =
        (homP (R := ℝ) (fun i => (((gb bx i).a.natAbs : ℤ) + ((gb bx i).b.natAbs : ℤ) : ℝ))
        (fun i => (((gb bx i).q.natAbs : ℤ) * 2 : ℝ)) e.ab).2 := by
      apply homP_congr
      intro i hi
      rw [Ex.dg_ab] at hi
      have hi' : i < m := by omega
      have hl : (List.replicate m (1 : ℝ)).length = m := by simp
      constructor
      · simp only [Ut]; rw [ev_Ua m _ hl _ _ i hi']; simp [List.getD_eq_getElem?_getD, hi']
      · simp only [Zt]; rw [ev_Za m _ hl _ i hi']; simp [List.getD_eq_getElem?_getD, hi']; norm_num
    rw [h3, ← h2] at h1
    exact_mod_cast h1
  have hM0 : 0 ≤ M := by rw [← hMeq]; exact evZ_nonneg m Gt _ hGt0 (by simp)
  set w := Nat.log2 M.toNat + 3 with hw
  have hw1 : 1 ≤ w := by omega
  have hB2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw1
  -- leaves of G are small
  have hleafM : Leaves (fun c => |c| ≤ M) m G := by
    have := leaf_le_total m Gt hGt0
    rw [hMeq] at this
    exact dom_leaves m G Gt M hdom this
  have hMlt : 2 * M < ((2 ^ w : ℕ) : ℤ) := by
    have h1 : M.toNat < 2 ^ (M.toNat.log2 + 1) := Nat.lt_log2_self
    have h2 : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM0
    have h3 : 2 ^ w = 4 * 2 ^ (M.toNat.log2 + 1) := by rw [hw]; ring
    have : 2 * M.toNat < 2 ^ w := by omega
    have := (Int.ofNat_lt).mpr this
    push_cast at this; rw [h2] at this; exact this
  have hleaf : Leaves (fun c => 2 * |c| < ((2 ^ w : ℕ) : ℤ)) m G :=
    leaves_mono _ _ m G hleafM (fun z hz => by linarith)
  -- Kronecker value
  set Ys := pts (2 ^ w) Dm with hYs
  set K := (homP (R := ℤ) (fun i => (gb bx i).a + (gb bx i).b * Ys.getD i 0)
    (fun i => (gb bx i).q * (1 + Ys.getD i 0)) e).2 with hK
  have hKeq : evZ m Ys G = (K.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hK0]
    have h1 := evZ_cast m Ys G
    rw [hG, ev_homP] at h1
    have h2 : ((K : ℤ) : ℝ) = (homP (R := ℝ) (fun i => (((gb bx i).a + (gb bx i).b * Ys.getD i 0 : ℤ) : ℝ))
        (fun i => (((gb bx i).q * (1 + Ys.getD i 0) : ℤ) : ℝ)) e).2 := by
      have := ev_homP (R := ℤ) [] (fun i => (gb bx i).a + (gb bx i).b * Ys.getD i 0)
        (fun i => (gb bx i).q * (1 + Ys.getD i 0)) e
      rw [hK]; simpa using this
    have hlY : (Ys.map (Int.cast : ℤ → ℝ)).length = m := by simp [hYs, length_pts, hDmlen]
    have h3 : (homP (R := ℝ) (fun i => ev (Ys.map (Int.cast : ℤ → ℝ)) (Ua i))
        (fun i => ev (Ys.map (Int.cast : ℤ → ℝ)) (Za i)) e).2 =
        (homP (R := ℝ) (fun i => (((gb bx i).a + (gb bx i).b * Ys.getD i 0 : ℤ) : ℝ))
        (fun i => (((gb bx i).q * (1 + Ys.getD i 0) : ℤ) : ℝ)) e).2 := by
      apply homP_congr
      intro i hi
      have hi' : i < m := by omega
      constructor
      · simp only [Ua]; rw [ev_Ua m _ hlY _ _ i hi', getD_map_cast]; push_cast; ring
      · simp only [Za]; rw [ev_Za m _ hlY _ i hi', getD_map_cast]; push_cast; ring
    rw [h3, ← h2] at h1
    exact_mod_cast h1
  have hSD := smallDigits_sound hw1 _ _ _ hsd
  have hpos : Leaves (fun c => 0 ≤ c) m G :=
    kron_nonneg hB2 m Dm G K.toNat hDmlen hshape hleaf hKeq hSD
  -- half-open box
  have halfopen : ∀ ρ : ℕ → ℝ, (∀ i < m, ((gb bx i).a : ℝ) / (gb bx i).q ≤ ρ i ∧
      ρ i < ((gb bx i).b : ℝ) / (gb bx i).q) → 0 ≤ e.eval ρ := by
    intro ρ hρ
    let y : ℕ → ℝ := fun i => ((gb bx i).q * ρ i - (gb bx i).a) / ((gb bx i).b - (gb bx i).q * ρ i)
    have hyfacts : ∀ i < m, 0 ≤ y i ∧ (0 : ℝ) < (gb bx i).b - (gb bx i).q * ρ i ∧ (0 : ℝ) < (gb bx i).q := by
      intro i hi
      obtain ⟨hq0, _⟩ := hq i hi
      have hq' : (0 : ℝ) < (gb bx i).q := by exact_mod_cast hq0
      obtain ⟨h1, h2⟩ := hρ i hi
      rw [div_le_iff₀ hq'] at h1
      rw [lt_div_iff₀ hq'] at h2
      exact ⟨div_nonneg (by linarith) (by linarith), by linarith, hq'⟩
    set ys := (List.range m).map y with hys
    have hysl : ys.length = m := by simp [hys]
    have hysget : ∀ i < m, ys.getD i 0 = y i := by
      intro i hi; simp [hys, List.getD_eq_getElem?_getD, hi]
    have hev := ev_nonneg_leaves m G ys hpos (by
      intro t ht; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      exact (hyfacts i (List.mem_range.mp hi)).1)
    rw [hG, ev_homP] at hev
    let Us : ℕ → ℝ := fun i => if i < m then (gb bx i).a + (gb bx i).b * y i else ρ i
    let Zs : ℕ → ℝ := fun i => if i < m then (gb bx i).q * (1 + y i) else 1
    have hZs : ∀ i, 0 < Zs i := by
      intro i; simp only [Zs]; split_ifs with hi
      · have := hyfacts i hi; exact mul_pos this.2.2 (by linarith [this.1])
      · norm_num
    have hcong : (homP (R := ℝ) (fun i => ev ys (Ua i)) (fun i => ev ys (Za i)) e).2 = (homP Us Zs e).2 := by
      apply homP_congr
      intro i hi
      have hi' : i < m := by omega
      simp only [Ua, Za, Us, Zs, if_pos hi']
      rw [ev_Ua m ys hysl _ _ i hi', ev_Za m ys hysl _ i hi', hysget i hi']
      exact ⟨rfl, rfl⟩
    rw [hcong, homP_real Us Zs (fun i => (hZs i).ne')] at hev
    have hz := zall_pos Zs hZs 0 e.dg
    have hev' : 0 ≤ e.eval (fun i => Us i / Zs i) := (mul_nonneg_iff_of_pos_left hz).mp hev
    rwa [eval_congr _ ρ e (fun i hi => by
      have hi' : i < m := by omega
      simp only [Us, Zs, if_pos hi']
      obtain ⟨hy0, hden, hq'⟩ := hyfacts i hi'
      have hy1 : (0 : ℝ) < 1 + y i := by linarith
      rw [div_eq_iff (by positivity)]
      have hyy : y i * ((gb bx i).b - (gb bx i).q * ρ i) = (gb bx i).q * ρ i - (gb bx i).a := by
        simp only [y]; field_simp
      nlinarith [hyy])] at hev'
  -- closed box via endpoints
  have hbounds := inBox_getD bx xs hB
  let α : ℕ → ℝ := fun i => xs.getD i 0
  let β : ℕ → ℝ := fun i => if i < m then ((gb bx i).a : ℝ) / (gb bx i).q - xs.getD i 0 else 0
  obtain ⟨L, hL, hLip⟩ := eval_affine α β e
  have hfin : 0 ≤ (fun t => e.eval (fun i => α i + t * β i)) 0 := by
   apply nonneg_at_zero (fun t => e.eval (fun i => α i + t * β i)) L hL
   · intro t ht ht1
     have : (fun i => α i + 0 * β i) = α := by funext i; ring
     simp only [this]
     exact hLip t ht ht1
   · intro t ht ht1
     apply halfopen
     intro i hi
     obtain ⟨hq0, hab⟩ := hq i hi
     have hq' : (0 : ℝ) < (gb bx i).q := by exact_mod_cast hq0
     have hab' : ((gb bx i).a : ℝ) / (gb bx i).q < ((gb bx i).b : ℝ) / (gb bx i).q := by
       apply div_lt_div_of_pos_right _ hq'; exact_mod_cast hab
     obtain ⟨h1, h2⟩ := hbounds i hi
     simp only [α, β, if_pos hi]
     constructor <;> nlinarith
  simpa [α] using hfin

end PC
