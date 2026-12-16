import EllFormal.Ell

/-!
# The chain-scaled residual and its relation to the lumped generator

`resChain n r P i j a b` is the residual of the certificate `ψ = r^{-m} P` in the time scale where all
rates are multiplied by `2n(n+1)`; it is exactly the quantity checked by the Python/LP certificates.
-/

open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false

namespace EllGraph
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- chain-scaled residual (state `(i,j,a,b)`, hub bits `a b ∈ {0,1}`) -/
def resChain (n : ℕ) (r : K) (P : ℕ → ℕ → ℕ → ℕ → K) (i j a b : ℕ) : K :=
  let S : K := (n : K) + 1; let H : K := 2 * n
  let p := P i j a b
  ((n - i : ℕ) : K) * (((i : K) + j) * S + a * H) * (r * p - P (i + 1) j a b)
  + ((n - j : ℕ) : K) * (((i : K) + j) * S + b * H) * (r * p - P i (j + 1) a b)
  + (if a = 0 then ((i : K) * S + b * H) * (r * p - P i j 1 b) else 0)
  + (if b = 0 then ((j : K) * S + a * H) * (r * p - P i j a 1) else 0)
  + (i : K) * ((((n - i : ℕ) : K) + ((n - j : ℕ) : K)) * S + ((1 - a : ℕ) : K) * H) * (p - r * P (i - 1) j a b)
  + (j : K) * ((((n - i : ℕ) : K) + ((n - j : ℕ) : K)) * S + ((1 - b : ℕ) : K) * H) * (p - r * P i (j - 1) a b)
  + (if a = 1 then (((n - i : ℕ) : K) * S + ((1 - b : ℕ) : K) * H) * (p - r * P i j 0 b) else 0)
  + (if b = 1 then (((n - j : ℕ) : K) * S + ((1 - a : ℕ) : K) * H) * (p - r * P i j a 0) else 0)
  - ((n : K) * ((a : K) + b) - i - j)

lemma downA_aux {r : K} (hr : r ≠ 0) (c b x y : ℕ) (X Q R : K) :
    (c : K) * X * ((r⁻¹) ^ (c - 1 + b + x + y) * Q - (r⁻¹) ^ (c + b + x + y) * R)
      = (c : K) * X * ((r⁻¹) ^ (c + b + x + y) * (r * Q - R)) := by
  rcases c with _ | k
  · simp
  · have : k + 1 - 1 + b + x + y = k + b + x + y := by omega
    rw [this, show k + 1 + b + x + y = (k + b + x + y) + 1 by omega, pow_succ]
    field_simp

lemma downB_aux {r : K} (hr : r ≠ 0) (a c x y : ℕ) (X Q R : K) :
    (c : K) * X * ((r⁻¹) ^ (a + (c - 1) + x + y) * Q - (r⁻¹) ^ (a + c + x + y) * R)
      = (c : K) * X * ((r⁻¹) ^ (a + c + x + y) * (r * Q - R)) := by
  rcases c with _ | k
  · simp
  · have : a + (k + 1 - 1) + x + y = a + k + x + y := by omega
    rw [this, show a + (k + 1) + x + y = (a + k + x + y) + 1 by omega, pow_succ]
    field_simp

set_option maxHeartbeats 4000000 in
/-- The lumped supersolution inequality follows from nonnegativity of the chain residual. -/
theorem lumped_of_resChain {n : ℕ} (hn : 2 ≤ n) {r : K} (hr : 0 < r) (Pc : ℕ → ℕ → ℕ → ℕ → K)
    (cA cB hA hB : ℕ) (hcA : cA ≤ n) (hcB : cB ≤ n) (hhA : hA ≤ 1) (hhB : hB ≤ 1)
    (hres : 0 ≤ resChain n r Pc cA cB hA hB) :
    LG n r (fun a b c d => (r⁻¹) ^ (a + b + c + d) * (((n : K) - 1) * Pc a b c d)) cA cB hA hB ≤
      -((r⁻¹) ^ (cA + cB + hA + hB)) * (((cA : K) + cB) * (1 - ((2 * (n : K) - 1) * iC n + iH n))
        + ((hA : K) + hB) * (1 - ((n : K) * iC n + iH n))) := by
  have hn0 : (n : K) ≠ 0 := by have : (2:K) ≤ n := by exact_mod_cast hn
                               linarith
  have hn1 : (n : K) + 1 ≠ 0 := by positivity
  have hr0 : r ≠ 0 := ne_of_gt hr
  have key : LG n r (fun a b c d => (r⁻¹) ^ (a + b + c + d) * (((n : K) - 1) * Pc a b c d)) cA cB hA hB
      + (r⁻¹) ^ (cA + cB + hA + hB) * (((cA : K) + cB) * (1 - ((2 * (n : K) - 1) * iC n + iH n))
        + ((hA : K) + hB) * (1 - ((n : K) * iC n + iH n)))
      = -((r⁻¹) ^ (cA + cB + hA + hB)) * (((n : K) - 1) / (2 * n * (n + 1))) * resChain n r Pc cA cB hA hB := by
    unfold LG resChain iC iH
    simp only []
    rw [downA_aux hr0, downB_aux hr0]
    rcases (by omega : hA = 0 ∨ hA = 1) with rfl | rfl <;> rcases (by omega : hB = 0 ∨ hB = 1) with rfl | rfl <;>
    · simp only [if_pos, if_neg, one_ne_zero, zero_ne_one, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one,
        ne_eq, not_false_eq_true, inv_pow]
      push_cast
      field_simp
      ring
  have hpos : 0 < (r⁻¹) ^ (cA + cB + hA + hB) * (((n : K) - 1) / (2 * n * (n + 1))) := by
    have : (2:K) ≤ n := by exact_mod_cast hn
    apply mul_pos (by positivity); apply div_pos (by linarith); positivity
  nlinarith [key, mul_nonneg hpos.le hres]

end EllGraph

namespace EllGraph
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The chain residual is invariant under exchanging the two halves (with a symmetric `P`). -/
theorem resChain_swap (n : ℕ) (r : K) (Pc : ℕ → ℕ → ℕ → ℕ → K) (hs : ∀ i j a b, Pc i j a b = Pc j i b a)
    (i j a b : ℕ) : resChain n r Pc j i b a = resChain n r Pc i j a b := by
  unfold resChain
  simp only []
  rw [hs j i b a, hs (j + 1) i b a, hs j (i + 1) b a, hs j i 1 a, hs j i b 1, hs (j - 1) i b a, hs j (i - 1) b a,
    hs j i 0 a, hs j i b 0]
  split_ifs <;> ring

end EllGraph
