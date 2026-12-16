import EllFormal.Poly
import EllFormal.Resid

/-!
# Residual formulas over verified polynomials

* `resGH` : the chain residual at a fixed state of a fixed `ℓ_{2n+2}`, homogenised in `r = rN/rD`
  and with the `D`-term multiplied by `cD` (so that numerators with a common denominator can be used).
* `resUH` : the same residual written in the scaled variables `x = i/n`, `y = j/n`, `e = 1/n`
  (multiplied by `e³`), for the uniform certificates.
* `quadPH` : the homogenised quadratic ansatz.
-/

open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false

namespace PC
open Coef
variable {R : Type} [Coef R]

def sub (a b : R) : R := add a (neg b)
@[simp] lemma ev_sub (xs : List ℝ) (a b : R) : ev xs (sub a b) = ev xs a - ev xs b := by
  simp [sub]; ring

/-- homogenised chain residual -/
def resGH (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) : R :=
  let p := P i j a b
  let S : ℤ := n + 1
  let H : ℤ := 2 * n
  let ni : ℤ := ((n - i : ℕ) : ℤ)
  let nj : ℤ := ((n - j : ℕ) : ℤ)
  let a' : ℤ := a
  let b' : ℤ := b
  let na : ℤ := ((1 - a : ℕ) : ℤ)
  let nb : ℤ := ((1 - b : ℕ) : ℤ)
  let up : ℤ → R → R := fun w t => mul (ofInt w) (sub (mul rN p) (mul rD t))
  let dn : ℤ → R → R := fun w t => mul (ofInt w) (sub (mul rD p) (mul rN t))
  sub (add (add (add (add (add (add (add
    (up (ni * ((i + j) * S + a' * H)) (P (i + 1) j a b))
    (up (nj * ((i + j) * S + b' * H)) (P i (j + 1) a b)))
    (if a = 0 then up (i * S + b' * H) (P i j 1 b) else zero))
    (if b = 0 then up (j * S + a' * H) (P i j a 1) else zero))
    (dn (i * ((ni + nj) * S + na * H)) (P (i - 1) j a b)))
    (dn (j * ((ni + nj) * S + nb * H)) (P i (j - 1) a b)))
    (if a = 1 then dn (ni * S + nb * H) (P i j 0 b) else zero))
    (if b = 1 then dn (nj * S + na * H) (P i j a 0) else zero))
    (mul cD (mul rD (ofInt (n * (a' + b') - i - j))))

set_option maxHeartbeats 2000000 in
theorem ev_resGH (xs : List ℝ) (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R)
    (c : ℝ) (Pc : ℕ → ℕ → ℕ → ℕ → ℝ) (hP : ∀ i j a b, ev xs (P i j a b) = c * Pc i j a b)
    (hc : ev xs cD = c) (hD : ev xs rD ≠ 0) :
    ev xs (resGH n i j a b rN rD cD P) = c * ev xs rD * resChain n (ev xs rN / ev xs rD) Pc i j a b := by
  subst hc
  unfold resGH resChain
  split_ifs <;> (try subst_vars) <;> (try contradiction) <;>
    simp only [ev_sub, ev_add, ev_mul, ev_ofInt, hP, ev_zero] <;> push_cast <;> field_simp <;> ring

/-- homogenised quadratic ansatz: `z² P_ab(x/z, y/z)` with the 13 parameters `θ 0 … θ 12`
(order a1 a2 a3 | b0 … b5 | c0 … c3). -/
def quadPH (θ : ℕ → R) (X Y Z : R) (a b : ℕ) : R :=
  if a = 0 ∧ b = 0 then
    add (add (mul (θ 0) (mul (add X Y) Z)) (mul (θ 1) (add (mul X X) (mul Y Y)))) (mul (θ 2) (mul X Y))
  else if a = 1 ∧ b = 0 then
    add (add (add (add (add (mul (θ 3) (mul Z Z)) (mul (θ 4) (mul X Z))) (mul (θ 5) (mul Y Z)))
      (mul (θ 6) (mul X X))) (mul (θ 7) (mul X Y))) (mul (θ 8) (mul Y Y))
  else if a = 0 ∧ b = 1 then
    add (add (add (add (add (mul (θ 3) (mul Z Z)) (mul (θ 4) (mul Y Z))) (mul (θ 5) (mul X Z)))
      (mul (θ 6) (mul Y Y))) (mul (θ 7) (mul X Y))) (mul (θ 8) (mul X X))
  else
    add (add (add (mul (θ 9) (mul Z Z)) (mul (θ 10) (mul (add X Y) Z))) (mul (θ 11) (add (mul X X) (mul Y Y))))
      (mul (θ 12) (mul X Y))

/-- real version -/
noncomputable def quadR (θ : ℕ → ℝ) (x y z : ℝ) (a b : ℕ) : ℝ :=
  if a = 0 ∧ b = 0 then θ 0 * ((x + y) * z) + θ 1 * (x * x + y * y) + θ 2 * (x * y)
  else if a = 1 ∧ b = 0 then
    θ 3 * (z * z) + θ 4 * (x * z) + θ 5 * (y * z) + θ 6 * (x * x) + θ 7 * (x * y) + θ 8 * (y * y)
  else if a = 0 ∧ b = 1 then
    θ 3 * (z * z) + θ 4 * (y * z) + θ 5 * (x * z) + θ 6 * (y * y) + θ 7 * (x * y) + θ 8 * (x * x)
  else θ 9 * (z * z) + θ 10 * ((x + y) * z) + θ 11 * (x * x + y * y) + θ 12 * (x * y)

theorem ev_quadPH (xs : List ℝ) (θ : ℕ → R) (X Y Z : R) (a b : ℕ) :
    ev xs (quadPH θ X Y Z a b) = quadR (fun k => ev xs (θ k)) (ev xs X) (ev xs Y) (ev xs Z) a b := by
  unfold quadPH quadR; split_ifs <;> simp

lemma quadR_hom (θ : ℕ → ℝ) (x y z : ℝ) (a b : ℕ) (hz : z ≠ 0) :
    quadR θ x y z a b = z ^ 2 * quadR θ (x / z) (y / z) 1 a b := by
  unfold quadR; split_ifs <;> field_simp <;> ring

lemma quadR_scale (θ : ℕ → ℝ) (c x y z : ℝ) (a b : ℕ) :
    quadR (fun k => c * θ k) x y z a b = c * quadR θ x y z a b := by
  unfold quadR; split_ifs <;> ring

lemma quadR_00 (θ : ℕ → ℝ) (z : ℝ) : quadR θ 0 0 z 0 0 = 0 := by simp [quadR]

/-- the residual in scaled variables (times `e³`), homogenised in `r = rN/rD` -/
def resUH (X Y E rN rD cD : R) (a b : ℕ) (Q : R → R → ℕ → ℕ → R) : R :=
  let p := Q X Y a b
  let one : R := ofInt 1
  let two : R := ofInt 2
  let A : R := ofInt a
  let B : R := ofInt b
  let nA : R := sub one A
  let nB : R := sub one B
  let oE : R := add one E
  let sXY : R := add X Y
  let cXY : R := sub two sXY
  let up : R → R → R := fun w t => mul w (sub (mul rN p) (mul rD t))
  let dn : R → R → R := fun w t => mul w (sub (mul rD p) (mul rN t))
  sub (add (add (add (add (add (add (add
    (up (mul (sub one X) (add (mul sXY oE) (mul two (mul A E)))) (Q (add X E) Y a b))
    (up (mul (sub one Y) (add (mul sXY oE) (mul two (mul B E)))) (Q X (add Y E) a b)))
    (if a = 0 then up (mul E (add (mul X oE) (mul two (mul B E)))) (Q X Y 1 b) else zero))
    (if b = 0 then up (mul E (add (mul Y oE) (mul two (mul A E)))) (Q X Y a 1) else zero))
    (dn (mul X (add (mul cXY oE) (mul two (mul nA E)))) (Q (sub X E) Y a b)))
    (dn (mul Y (add (mul cXY oE) (mul two (mul nB E)))) (Q X (sub Y E) a b)))
    (if a = 1 then dn (mul E (add (mul (sub one X) oE) (mul two (mul nB E)))) (Q X Y 0 b) else zero))
    (if b = 1 then dn (mul E (add (mul (sub one Y) oE) (mul two (mul nA E)))) (Q X Y a 0) else zero))
    (mul cD (mul rD (mul (mul E E) (sub (add A B) sXY))))

/-- real version -/
noncomputable def resUR (x y e rN rD cD : ℝ) (a b : ℕ) (Q : ℝ → ℝ → ℕ → ℕ → ℝ) : ℝ :=
  let p := Q x y a b
  (1 - x) * ((x + y) * (1 + e) + 2 * (a * e)) * (rN * p - rD * Q (x + e) y a b)
  + (1 - y) * ((x + y) * (1 + e) + 2 * (b * e)) * (rN * p - rD * Q x (y + e) a b)
  + (if a = 0 then e * (x * (1 + e) + 2 * (b * e)) * (rN * p - rD * Q x y 1 b) else 0)
  + (if b = 0 then e * (y * (1 + e) + 2 * (a * e)) * (rN * p - rD * Q x y a 1) else 0)
  + x * ((2 - (x + y)) * (1 + e) + 2 * ((1 - a) * e)) * (rD * p - rN * Q (x - e) y a b)
  + y * ((2 - (x + y)) * (1 + e) + 2 * ((1 - b) * e)) * (rD * p - rN * Q x (y - e) a b)
  + (if a = 1 then e * ((1 - x) * (1 + e) + 2 * ((1 - b) * e)) * (rD * p - rN * Q x y 0 b) else 0)
  + (if b = 1 then e * ((1 - y) * (1 + e) + 2 * ((1 - a) * e)) * (rD * p - rN * Q x y a 0) else 0)
  - cD * (rD * (e * e * ((a + b) - (x + y))))

set_option maxHeartbeats 2000000 in
theorem ev_resUH (xs : List ℝ) (X Y E rN rD cD : R) (a b : ℕ) (Q : R → R → ℕ → ℕ → R)
    (Qr : ℝ → ℝ → ℕ → ℕ → ℝ) (hQ : ∀ X Y a b, ev xs (Q X Y a b) = Qr (ev xs X) (ev xs Y) a b) :
    ev xs (resUH X Y E rN rD cD a b Q) =
      resUR (ev xs X) (ev xs Y) (ev xs E) (ev xs rN) (ev xs rD) (ev xs cD) a b Qr := by
  unfold resUH resUR
  split_ifs <;> (try subst_vars) <;> (try contradiction) <;>
    simp only [ev_sub, ev_add, ev_mul, ev_ofInt, hQ, ev_zero] <;> push_cast <;> ring

set_option maxHeartbeats 4000000 in
/-- The scaled residual is `c · rD · e³ ·` the chain residual of `Pc i j a b = Qr (i/n) (j/n) a b`. -/
theorem resUR_chain (n i j a b : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n) (ha : a ≤ 1) (hb : b ≤ 1)
    (rN rD c : ℝ) (hD : rD ≠ 0) (Qr : ℝ → ℝ → ℕ → ℕ → ℝ) :
    resUR ((i : ℝ) / n) ((j : ℝ) / n) (1 / n) rN rD c a b (fun x y a b => c * Qr x y a b)
      = c * rD * (1 / (n : ℝ)) ^ 3 * resChain n (rN / rD) (fun i j a b => Qr ((i : ℝ) / n) ((j : ℝ) / n) a b) i j a b := by
  have hn0 : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have e1 : ((i + 1 : ℕ) : ℝ) / n = (i : ℝ) / n + 1 / n := by push_cast; ring
  have e2 : ((j + 1 : ℕ) : ℝ) / n = (j : ℝ) / n + 1 / n := by push_cast; ring
  have hni : ((n - i : ℕ) : ℝ) = n - i := by rw [Nat.cast_sub hi]
  have hnj : ((n - j : ℕ) : ℝ) = n - j := by rw [Nat.cast_sub hj]
  have hna : ((1 - a : ℕ) : ℝ) = 1 - a := by rw [Nat.cast_sub ha]; simp
  have hnb : ((1 - b : ℕ) : ℝ) = 1 - b := by rw [Nat.cast_sub hb]; simp
  have sh : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / n - 1 / n = (k : ℝ) / n := by intro k; push_cast; field_simp; ring
  unfold resUR resChain
  simp only [e1, e2, hni, hnj, hna, hnb]
  rcases i with _ | k <;> rcases j with _ | l <;>
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
  · simp only [sh, Nat.add_sub_cancel, if_pos, if_neg, one_ne_zero, zero_ne_one, ne_eq, not_false_eq_true,
      Nat.cast_zero, Nat.cast_one, zero_div, zero_mul, mul_zero, sub_zero, zero_sub, zero_add, add_zero]
    all_goals (try field_simp)
    all_goals ring
