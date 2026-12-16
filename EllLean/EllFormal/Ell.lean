import EllFormal.Core
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The ℓ-graph `ℓ_{2n+2}`

Vertices: clique vertices `(k, s)` with `k : Fin n`, side `s : Bool` (`false` = `A`, `true` = `B`),
and two hubs `s : Bool` (`false` = `a`, `true` = `b`).  The `2n` clique vertices form `K_{2n}`;
hub `s` is adjacent to the `n` clique vertices of side `s` and to the other hub.
-/

open Finset BdMoran
set_option linter.unusedSectionVars false

namespace EllGraph

abbrev LV (n : ℕ) := (Fin n × Bool) ⊕ Bool

def adjB {n : ℕ} : LV n → LV n → Bool
  | .inl p, .inl q => decide (p ≠ q)
  | .inl p, .inr h => decide (p.2 = h)
  | .inr h, .inl q => decide (q.2 = h)
  | .inr h, .inr h' => decide (h ≠ h')

def G (n : ℕ) : FGraph (LV n) where
  adj u v := adjB u v = true
  dec := fun u v => inferInstanceAs (Decidable (adjB u v = true))
  symm := by
    intro u v h
    cases u with
    | inl p => cases v with
      | inl q => simp only [adjB, decide_eq_true_eq] at h ⊢; exact Ne.symm h
      | inr k => simpa [adjB] using h
    | inr k => cases v with
      | inl q => simpa [adjB] using h
      | inr k' => simp only [adjB, decide_eq_true_eq] at h ⊢; exact Ne.symm h
  irrefl := by intro v; cases v <;> simp [adjB]

variable {n : ℕ}

@[simp] lemma adj_cc (p q : Fin n × Bool) : (G n).adj (.inl p) (.inl q) ↔ p ≠ q := by simp [G, adjB]
@[simp] lemma adj_ch (p : Fin n × Bool) (h : Bool) : (G n).adj (.inl p) (.inr h) ↔ p.2 = h := by simp [G, adjB]
@[simp] lemma adj_hc (h : Bool) (q : Fin n × Bool) : (G n).adj (.inr h) (.inl q) ↔ q.2 = h := by simp [G, adjB]
@[simp] lemma adj_hh (h h' : Bool) : (G n).adj (.inr h) (.inr h') ↔ h ≠ h' := by simp [G, adjB]

lemma sum_LV {M : Type*} [AddCommMonoid M] (f : LV n → M) :
    ∑ v, f v = (∑ k : Fin n, f (.inl (k, false))) + (∑ k : Fin n, f (.inl (k, true)))
      + f (.inr false) + f (.inr true) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [sum_add_distrib]; ac_rfl

lemma count_ne (s : Bool) (p : Fin n × Bool) :
    (∑ k : Fin n, (if (k, s) ≠ p then 1 else 0 : ℕ)) = if s = p.2 then n - 1 else n := by
  by_cases hs : s = p.2
  · simp only [hs, if_true]
    have : ∀ k : Fin n, ((k, p.2) ≠ p ↔ k ≠ p.1) := by
      intro k; constructor
      · intro h hk; exact h (by rw [hk])
      · intro h hk; exact h (by rw [← hk])
    simp only [this]; rw [sum_boole]; simp [filter_ne', card_erase_of_mem]
  · simp only [hs, if_false]
    have : ∀ k : Fin n, (k, s) ≠ p := fun k h => hs (by rw [← h])
    simp [this]

lemma deg_clique (p : Fin n × Bool) : (G n).deg (.inl p) = 2 * n := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact p.1.elim0)
  unfold FGraph.deg; rw [card_filter, sum_LV]
  simp only [G, adjB, decide_eq_true_eq, ne_comm (a := p)]
  rw [count_ne, count_ne]
  cases hp : p.2 <;> simp <;> omega

lemma deg_hub (h : Bool) : (G n).deg (.inr h) = n + 1 := by
  unfold FGraph.deg; rw [card_filter, sum_LV]
  simp only [G, adjB, decide_eq_true_eq]
  cases h <;> simp

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma invd_clique (p : Fin n × Bool) : (G n).invd (.inl p) = ((2 * n : ℕ) : K)⁻¹ := by
  simp [FGraph.invd, deg_clique]

lemma invd_hub (h : Bool) : (G n).invd (.inr h) = ((n + 1 : ℕ) : K)⁻¹ := by
  simp [FGraph.invd, deg_hub]

lemma deg_ne_zero (hn : 1 ≤ n) (v : LV n) : (G n).deg v ≠ 0 := by
  cases v with
  | inl p => rw [deg_clique]; omega
  | inr h => rw [deg_hub]; omega

/-! ### Type of a state -/

/-- number of mutant clique vertices on side `s` -/
def cnt (s : Bool) (S : Finset (LV n)) : ℕ := ∑ k : Fin n, if (Sum.inl (k, s) : LV n) ∈ S then 1 else 0
/-- hub indicator -/
def hb (s : Bool) (S : Finset (LV n)) : ℕ := if (Sum.inr s : LV n) ∈ S then 1 else 0

lemma cnt_le (s : Bool) (S : Finset (LV n)) : cnt s S ≤ n := by
  unfold cnt
  calc (∑ k : Fin n, if (Sum.inl (k, s) : LV n) ∈ S then 1 else 0) ≤ ∑ _k : Fin n, 1 :=
        sum_le_sum fun k _ => by split_ifs <;> simp
    _ = n := by simp

lemma hb_le (s : Bool) (S : Finset (LV n)) : hb s S ≤ 1 := by unfold hb; split_ifs <;> simp

lemma cnt_insert_same (s : Bool) (k : Fin n) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∉ S) :
    cnt s (insert (Sum.inl (k, s)) S) = cnt s S + 1 := by
  unfold cnt
  rw [← sum_erase_add _ _ (mem_univ k), ← sum_erase_add _ _ (mem_univ k)]
  have e1 : (if (Sum.inl (k, s) : LV n) ∈ insert (Sum.inl (k, s)) S then 1 else 0) = 1 := by simp
  have e2 : (if (Sum.inl (k, s) : LV n) ∈ S then 1 else 0) = 0 := by simp [h]
  rw [e1, e2, add_zero]
  congr 1; apply sum_congr rfl; intro k' hk'
  rw [mem_erase] at hk'
  have : ((Sum.inl (k', s) : LV n) ∈ insert (Sum.inl (k, s)) S ↔ (Sum.inl (k', s) : LV n) ∈ S) := by
    rw [mem_insert]; constructor
    · rintro (h1 | h1)
      · exact absurd (by simpa using h1) hk'.1
      · exact h1
    · intro h1; exact Or.inr h1
  rw [if_congr this rfl rfl]

lemma cnt_erase_same (s : Bool) (k : Fin n) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∈ S) :
    cnt s (S.erase (Sum.inl (k, s))) + 1 = cnt s S := by
  have h' : (Sum.inl (k, s) : LV n) ∉ S.erase (Sum.inl (k, s)) := by simp
  rw [← cnt_insert_same s k _ h', insert_erase h]

lemma cnt_insert_other (s t : Bool) (hst : s ≠ t) (k : Fin n) (S : Finset (LV n)) :
    cnt t (insert (Sum.inl (k, s)) S) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _
  have : ((Sum.inl (k', t) : LV n) ∈ insert (Sum.inl (k, s)) S ↔ (Sum.inl (k', t) : LV n) ∈ S) := by
    simp only [mem_insert, Sum.inl.injEq, Prod.mk.injEq]; constructor
    · rintro (⟨-, h1⟩ | h1); exact absurd h1.symm hst; exact h1
    · intro h1; exact Or.inr h1
  rw [if_congr this rfl rfl]

lemma cnt_erase_other (s t : Bool) (hst : s ≠ t) (k : Fin n) (S : Finset (LV n)) :
    cnt t (S.erase (Sum.inl (k, s))) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _
  have : ((Sum.inl (k', t) : LV n) ∈ S.erase (Sum.inl (k, s)) ↔ (Sum.inl (k', t) : LV n) ∈ S) := by
    simp only [mem_erase, ne_eq, Sum.inl.injEq, Prod.mk.injEq]; constructor
    · exact fun h1 => h1.2
    · intro h1; exact ⟨fun h2 => hst h2.2.symm, h1⟩
  rw [if_congr this rfl rfl]

lemma cnt_insert_hub (s t : Bool) (S : Finset (LV n)) : cnt t (insert (Sum.inr s) S) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _; simp
lemma cnt_erase_hub (s t : Bool) (S : Finset (LV n)) : cnt t (S.erase (Sum.inr s)) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _; simp
lemma hb_insert_clique (p : Fin n × Bool) (t : Bool) (S : Finset (LV n)) : hb t (insert (Sum.inl p) S) = hb t S := by
  unfold hb; simp
lemma hb_erase_clique (p : Fin n × Bool) (t : Bool) (S : Finset (LV n)) : hb t (S.erase (Sum.inl p)) = hb t S := by
  unfold hb; simp
lemma hb_insert_same (s : Bool) (S : Finset (LV n)) : hb s (insert (Sum.inr s) S) = 1 := by unfold hb; simp
lemma hb_erase_same (s : Bool) (S : Finset (LV n)) : hb s (S.erase (Sum.inr s)) = 0 := by unfold hb; simp
lemma hb_insert_other (s t : Bool) (h : s ≠ t) (S : Finset (LV n)) : hb t (insert (Sum.inr s) S) = hb t S := by
  unfold hb; simp [Ne.symm h]
lemma hb_erase_other (s t : Bool) (h : s ≠ t) (S : Finset (LV n)) : hb t (S.erase (Sum.inr s)) = hb t S := by
  unfold hb; simp [Ne.symm h]

/-! ### Rates in terms of the type -/

section rates
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `1/(2n)` and `1/(n+1)` -/
abbrev iC (n : ℕ) : K := ((2 * n : ℕ) : K)⁻¹
abbrev iH (n : ℕ) : K := ((n + 1 : ℕ) : K)⁻¹

lemma sum_mem (t : Bool) (S : Finset (LV n)) (c : K) :
    (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∈ S then c else 0) = (cnt t S : K) * c := by
  unfold cnt; push_cast; rw [sum_mul]; apply sum_congr rfl; intro k _; split_ifs <;> simp

lemma sum_nmem (t : Bool) (S : Finset (LV n)) (c : K) :
    (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∉ S then c else 0) = ((n - cnt t S : ℕ) : K) * c := by
  have h1 := sum_mem t S c
  have h2 : (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∈ S then c else 0)
      + (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∉ S then c else 0) = (n : K) * c := by
    rw [← sum_add_distrib]; rw [show (n : K) * c = ∑ _k : Fin n, c by simp]
    apply sum_congr rfl; intro k _; split_ifs <;> simp_all
  rw [Nat.cast_sub (cnt_le t S)]; linear_combination h2 - h1

lemma rate_clique_out (r : K) (k : Fin n) (s : Bool) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∉ S) :
    (G n).rate r S (Sum.inl (k, s)) = r * (((cnt false S : K) + cnt true S) * iC n + (hb s S : K) * iH n) := by
  unfold FGraph.rate; rw [if_neg h, sum_LV]
  simp only [adj_cc, adj_ch, adj_hc, adj_hh, invd_clique, invd_hub]
  have e : ∀ t : Bool, (∑ k' : Fin n, if (k, s) ≠ (k', t) ∧ (Sum.inl (k', t) : LV n) ∈ S then iC n else (0:K))
      = (cnt t S : K) * iC n := by
    intro t; rw [← sum_mem]; apply sum_congr rfl; intro k' _
    by_cases hm : (Sum.inl (k', t) : LV n) ∈ S
    · have : (k, s) ≠ (k', t) := fun he => h (by rw [he]; exact hm)
      simp [this, hm]
    · simp [hm]
  rw [e false, e true]; congr 1; unfold hb
  cases s <;> by_cases hh : (Sum.inr false : LV n) ∈ S <;> by_cases hh' : (Sum.inr true : LV n) ∈ S <;>
    simp [hh, hh', iC, iH] <;> (try push_cast) <;> (try ring_nf)

lemma rate_clique_in (r : K) (k : Fin n) (s : Bool) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∈ S) :
    (G n).rate r S (Sum.inl (k, s)) =
      (((n - cnt false S : ℕ) : K) + ((n - cnt true S : ℕ) : K)) * iC n + ((1 - hb s S : ℕ) : K) * iH n := by
  unfold FGraph.rate; rw [if_pos h, sum_LV]
  simp only [adj_cc, adj_ch, adj_hc, adj_hh, invd_clique, invd_hub]
  have e : ∀ t : Bool, (∑ k' : Fin n, if (k, s) ≠ (k', t) ∧ (Sum.inl (k', t) : LV n) ∉ S then iC n else (0:K))
      = ((n - cnt t S : ℕ) : K) * iC n := by
    intro t; rw [← sum_nmem]; apply sum_congr rfl; intro k' _
    by_cases hm : (Sum.inl (k', t) : LV n) ∈ S
    · simp [hm]
    · have : (k, s) ≠ (k', t) := fun he => hm (by rw [← he]; exact h)
      simp [this, hm]
  rw [e false, e true]; unfold hb; cases s <;> by_cases hh : (Sum.inr false : LV n) ∈ S <;>
    by_cases hh' : (Sum.inr true : LV n) ∈ S <;> simp [hh, hh', iC, iH] <;> (try push_cast) <;> (try ring_nf)

lemma rate_hub_out (r : K) (s : Bool) (S : Finset (LV n)) (h : (Sum.inr s : LV n) ∉ S) :
    (G n).rate r S (Sum.inr s) = r * ((cnt s S : K) * iC n + (hb (!s) S : K) * iH n) := by
  unfold FGraph.rate; rw [if_neg h, sum_LV]
  simp only [adj_cc, adj_ch, adj_hc, adj_hh, invd_clique, invd_hub]
  have e : ∀ t : Bool, (∑ k' : Fin n, if t = s ∧ (Sum.inl (k', t) : LV n) ∈ S then iC n else (0:K))
      = if t = s then (cnt t S : K) * iC n else 0 := by
    intro t; by_cases ht : t = s
    · simp only [ht, true_and, if_true]; exact sum_mem s S _
    · simp [ht]
  rw [e false, e true]; congr 1; unfold hb
  cases s <;> by_cases hh : (Sum.inr false : LV n) ∈ S <;> by_cases hh' : (Sum.inr true : LV n) ∈ S <;>
    simp [hh, hh', iC, iH] <;> (try push_cast) <;> (try ring_nf)

lemma rate_hub_in (r : K) (s : Bool) (S : Finset (LV n)) (h : (Sum.inr s : LV n) ∈ S) :
    (G n).rate r S (Sum.inr s) = ((n - cnt s S : ℕ) : K) * iC n + ((1 - hb (!s) S : ℕ) : K) * iH n := by
  unfold FGraph.rate; rw [if_pos h, sum_LV]
  simp only [adj_cc, adj_ch, adj_hc, adj_hh, invd_clique, invd_hub]
  have e : ∀ t : Bool, (∑ k' : Fin n, if t = s ∧ (Sum.inl (k', t) : LV n) ∉ S then iC n else (0:K))
      = if t = s then ((n - cnt t S : ℕ) : K) * iC n else 0 := by
    intro t; by_cases ht : t = s
    · simp only [ht, true_and, if_true]; exact sum_nmem s S _
    · simp [ht]
  rw [e false, e true]; unfold hb
  cases s <;> by_cases hh : (Sum.inr false : LV n) ∈ S <;> by_cases hh' : (Sum.inr true : LV n) ∈ S <;>
    simp_all [iC, iH] <;> (try push_cast) <;> (try ring_nf)

end rates

/-! ### Exact lumping onto `(cA, cB, hA, hB)` -/

section lumping
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the lumped (symmetry-reduced) generator, real-time rates -/
def LG (n : ℕ) (r : K) (F : ℕ → ℕ → ℕ → ℕ → K) (cA cB hA hB : ℕ) : K :=
  ((n - cA : ℕ) : K) * (r * (((cA : K) + cB) * iC n + (hA : K) * iH n)) * (F (cA + 1) cB hA hB - F cA cB hA hB)
  + (cA : K) * ((((n - cA : ℕ) : K) + ((n - cB : ℕ) : K)) * iC n + ((1 - hA : ℕ) : K) * iH n)
      * (F (cA - 1) cB hA hB - F cA cB hA hB)
  + ((n - cB : ℕ) : K) * (r * (((cA : K) + cB) * iC n + (hB : K) * iH n)) * (F cA (cB + 1) hA hB - F cA cB hA hB)
  + (cB : K) * ((((n - cA : ℕ) : K) + ((n - cB : ℕ) : K)) * iC n + ((1 - hB : ℕ) : K) * iH n)
      * (F cA (cB - 1) hA hB - F cA cB hA hB)
  + (if hA = 0 then r * ((cA : K) * iC n + (hB : K) * iH n) * (F cA cB 1 hB - F cA cB hA hB)
     else (((n - cA : ℕ) : K) * iC n + ((1 - hB : ℕ) : K) * iH n) * (F cA cB 0 hB - F cA cB hA hB))
  + (if hB = 0 then r * ((cB : K) * iC n + (hA : K) * iH n) * (F cA cB hA 1 - F cA cB hA hB)
     else (((n - cB : ℕ) : K) * iC n + ((1 - hA : ℕ) : K) * iH n) * (F cA cB hA 0 - F cA cB hA hB))

/-- the type of a state -/
def ty (S : Finset (LV n)) : ℕ × ℕ × ℕ × ℕ := (cnt false S, cnt true S, hb false S, hb true S)

lemma sum_ite_mem (t : Bool) (S : Finset (LV n)) (X Y : K) :
    (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∈ S then X else Y) = (cnt t S : K) * X + ((n - cnt t S : ℕ) : K) * Y := by
  rw [← sum_mem, ← sum_nmem, ← sum_add_distrib]; apply sum_congr rfl; intro k _; split_ifs <;> simp_all

/-- **Lumping theorem.** For a function of the type, the generator of the full Birth–death process on
`ℓ_{2n+2}` equals the lumped generator `LG`. -/
theorem gen_lump (r : K) (F : ℕ → ℕ → ℕ → ℕ → K) (S : Finset (LV n)) :
    (G n).gen r (fun T => F (cnt false T) (cnt true T) (hb false T) (hb true T)) S
      = LG n r F (cnt false S) (cnt true S) (hb false S) (hb true S) := by
  unfold FGraph.gen; rw [sum_LV]
  set cA := cnt false S; set cB := cnt true S; set hA := hb false S; set hB := hb true S
  have sideA : ∀ k : Fin n, (G n).rate r S (Sum.inl (k, false)) *
      (F (cnt false (FGraph.flip S (Sum.inl (k, false)))) (cnt true (FGraph.flip S (Sum.inl (k, false))))
        (hb false (FGraph.flip S (Sum.inl (k, false)))) (hb true (FGraph.flip S (Sum.inl (k, false)))) - F cA cB hA hB)
      = if (Sum.inl (k, false) : LV n) ∈ S then
          ((((n - cA : ℕ) : K) + ((n - cB : ℕ) : K)) * iC n + ((1 - hA : ℕ) : K) * iH n) * (F (cA - 1) cB hA hB - F cA cB hA hB)
        else (r * (((cA : K) + cB) * iC n + (hA : K) * iH n)) * (F (cA + 1) cB hA hB - F cA cB hA hB) := by
    intro k
    by_cases hm : (Sum.inl (k, false) : LV n) ∈ S
    · rw [if_pos hm, rate_clique_in r k false S hm]; unfold FGraph.flip; rw [if_pos hm]
      have e1 := cnt_erase_same false k S hm
      rw [cnt_erase_other false true (by decide), hb_erase_clique, hb_erase_clique]
      have : cnt false (S.erase (Sum.inl (k, false))) = cA - 1 := by omega
      rw [this]
    · rw [if_neg hm, rate_clique_out r k false S hm]; unfold FGraph.flip; rw [if_neg hm]
      rw [cnt_insert_same false k S hm, cnt_insert_other false true (by decide), hb_insert_clique, hb_insert_clique]
  have sideB : ∀ k : Fin n, (G n).rate r S (Sum.inl (k, true)) *
      (F (cnt false (FGraph.flip S (Sum.inl (k, true)))) (cnt true (FGraph.flip S (Sum.inl (k, true))))
        (hb false (FGraph.flip S (Sum.inl (k, true)))) (hb true (FGraph.flip S (Sum.inl (k, true)))) - F cA cB hA hB)
      = if (Sum.inl (k, true) : LV n) ∈ S then
          ((((n - cA : ℕ) : K) + ((n - cB : ℕ) : K)) * iC n + ((1 - hB : ℕ) : K) * iH n) * (F cA (cB - 1) hA hB - F cA cB hA hB)
        else (r * (((cA : K) + cB) * iC n + (hB : K) * iH n)) * (F cA (cB + 1) hA hB - F cA cB hA hB) := by
    intro k
    by_cases hm : (Sum.inl (k, true) : LV n) ∈ S
    · rw [if_pos hm, rate_clique_in r k true S hm]; unfold FGraph.flip; rw [if_pos hm]
      have e1 := cnt_erase_same true k S hm
      rw [cnt_erase_other true false (by decide), hb_erase_clique, hb_erase_clique]
      have : cnt true (S.erase (Sum.inl (k, true))) = cB - 1 := by omega
      rw [this]
    · rw [if_neg hm, rate_clique_out r k true S hm]; unfold FGraph.flip; rw [if_neg hm]
      rw [cnt_insert_same true k S hm, cnt_insert_other true false (by decide), hb_insert_clique, hb_insert_clique]
  rw [sum_congr rfl (fun k _ => sideA k), sum_congr rfl (fun k _ => sideB k), sum_ite_mem, sum_ite_mem]
  -- hubs
  have hubA : (G n).rate r S (Sum.inr false) *
      (F (cnt false (FGraph.flip S (Sum.inr false))) (cnt true (FGraph.flip S (Sum.inr false)))
        (hb false (FGraph.flip S (Sum.inr false))) (hb true (FGraph.flip S (Sum.inr false))) - F cA cB hA hB)
      = if hA = 0 then r * ((cA : K) * iC n + (hB : K) * iH n) * (F cA cB 1 hB - F cA cB hA hB)
        else (((n - cA : ℕ) : K) * iC n + ((1 - hB : ℕ) : K) * iH n) * (F cA cB 0 hB - F cA cB hA hB) := by
    by_cases hm : (Sum.inr false : LV n) ∈ S
    · have : hA = 1 := by simp [hA, hb, hm]
      rw [if_neg (by omega), rate_hub_in r false S hm]; unfold FGraph.flip; rw [if_pos hm]
      rw [cnt_erase_hub, cnt_erase_hub, hb_erase_same, hb_erase_other false true (by decide)]; rfl
    · have : hA = 0 := by simp [hA, hb, hm]
      rw [if_pos this, rate_hub_out r false S hm]; unfold FGraph.flip; rw [if_neg hm]
      rw [cnt_insert_hub, cnt_insert_hub, hb_insert_same, hb_insert_other false true (by decide)]; rfl
  have hubB : (G n).rate r S (Sum.inr true) *
      (F (cnt false (FGraph.flip S (Sum.inr true))) (cnt true (FGraph.flip S (Sum.inr true)))
        (hb false (FGraph.flip S (Sum.inr true))) (hb true (FGraph.flip S (Sum.inr true))) - F cA cB hA hB)
      = if hB = 0 then r * ((cB : K) * iC n + (hA : K) * iH n) * (F cA cB hA 1 - F cA cB hA hB)
        else (((n - cB : ℕ) : K) * iC n + ((1 - hA : ℕ) : K) * iH n) * (F cA cB hA 0 - F cA cB hA hB) := by
    by_cases hm : (Sum.inr true : LV n) ∈ S
    · have : hB = 1 := by simp [hB, hb, hm]
      rw [if_neg (by omega), rate_hub_in r true S hm]; unfold FGraph.flip; rw [if_pos hm]
      rw [cnt_erase_hub, cnt_erase_hub, hb_erase_same, hb_erase_other true false (by decide)]; rfl
    · have : hB = 0 := by simp [hB, hb, hm]
      rw [if_pos this, rate_hub_out r true S hm]; unfold FGraph.flip; rw [if_neg hm]
      rw [cnt_insert_hub, cnt_insert_hub, hb_insert_same, hb_insert_other true false (by decide)]; rfl
  rw [hubA, hubB]; unfold LG; ring

end lumping

/-! ### Temperatures, cardinality, connectivity -/
section misc
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma card_LV : Fintype.card (LV n) = 2 * n + 2 := by simp [LV]; ring

lemma count_neK (s : Bool) (p : Fin n × Bool) (c : K) :
    (∑ k : Fin n, if p ≠ (k, s) then c else 0) = ((if s = p.2 then n - 1 else n : ℕ) : K) * c := by
  rw [← count_ne s p, Nat.cast_sum, sum_mul]
  apply sum_congr rfl; intro k _
  by_cases hk : (k, s) = p
  · have : ¬ p ≠ (k, s) := by rw [hk]; simp
    simp [hk]
  · have : p ≠ (k, s) := fun h => hk h.symm
    simp [hk, this]

lemma temp_clique (hn : 1 ≤ n) (p : Fin n × Bool) :
    (G n).temp (.inl p) = (2 * (n : K) - 1) * iC n + iH n := by
  unfold FGraph.temp; rw [sum_LV]; simp only [adj_cc, adj_ch, invd_clique, invd_hub]
  rw [count_neK, count_neK]
  have hn0 : (n : K) ≠ 0 := by have : (0:K) < n := by exact_mod_cast hn
                               exact ne_of_gt this
  have hn1 : (n : K) + 1 ≠ 0 := by positivity
  cases hp : p.2 <;> simp [hp, Nat.cast_sub hn, iC, iH] <;> push_cast <;> field_simp <;> ring

lemma temp_hub (h : Bool) : (G n).temp (.inr h) = (n : K) * iC n + iH n := by
  unfold FGraph.temp; rw [sum_LV]; simp only [adj_hc, adj_hh, invd_clique, invd_hub]
  cases h <;> simp [iC, iH, sum_const, card_univ] <;> ring

lemma card_ty (S : Finset (LV n)) : S.card = cnt false S + cnt true S + hb false S + hb true S := by
  have : S.card = ∑ v : LV n, if v ∈ S then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [this, sum_LV]; rfl

end misc

section main
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma theta_ty (hn : 1 ≤ n) (S : Finset (LV n)) :
    ∑ v ∈ S, (1 - (G n).temp v) =
      ((cnt false S : K) + cnt true S) * (1 - ((2 * (n : K) - 1) * iC n + iH n))
      + ((hb false S : K) + hb true S) * (1 - ((n : K) * iC n + iH n)) := by
  have h1 : ∑ v ∈ S, (1 - (G n).temp (K := K) v) = ∑ v : LV n, if v ∈ S then (1 - (G n).temp (K := K) v) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h1, sum_LV]
  simp only [temp_clique hn, temp_hub]
  rw [sum_mem, sum_mem]; unfold hb
  by_cases ha : (Sum.inr false : LV n) ∈ S <;> by_cases hb' : (Sum.inr true : LV n) ∈ S <;> simp [ha, hb'] <;> ring

lemma connected (S : Finset (LV n)) (hne : S.Nonempty) (hnu : S ≠ univ) :
    ∃ v ∉ S, ∃ u ∈ S, (G n).adj v u := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
    by_contra h; push_neg at h; exact hnu (eq_univ_iff_forall.mpr h)
  cases w with
  | inl q =>
    cases u with
    | inl p => exact ⟨.inl q, hw, .inl p, hu, by simp; intro h; rw [h] at hw; exact hw hu⟩
    | inr h =>
      by_cases hq : q.2 = h
      · exact ⟨.inl q, hw, .inr h, hu, by simp [hq]⟩
      · by_cases hg : (Sum.inr q.2 : LV n) ∈ S
        · exact ⟨.inl q, hw, .inr q.2, hg, by simp⟩
        · exact ⟨.inr q.2, hg, .inr h, hu, by simp [hq]⟩
  | inr h =>
    cases u with
    | inl p =>
      by_cases hp : p.2 = h
      · exact ⟨.inr h, hw, .inl p, hu, by simp [hp]⟩
      · by_cases hg : (Sum.inr p.2 : LV n) ∈ S
        · exact ⟨.inr h, hw, .inr p.2, hg, by simp; exact fun e => hp e.symm⟩
        · exact ⟨.inr p.2, hg, .inl p, hu, by simp⟩
    | inr h' => exact ⟨.inr h, hw, .inr h', hu, by simp; intro e; rw [e] at hw; exact hw hu⟩

end main

section final
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma cnt_empty (s : Bool) : cnt s (∅ : Finset (LV n)) = 0 := by simp [cnt]
lemma hb_empty (s : Bool) : hb s (∅ : Finset (LV n)) = 0 := by simp [hb]
lemma cnt_univ (s : Bool) : cnt s (univ : Finset (LV n)) = n := by simp [cnt]
lemma hb_univ (s : Bool) : hb s (univ : Finset (LV n)) = 1 := by simp [hb]

lemma cnt_single_clique (s t : Bool) (k : Fin n) : cnt t ({Sum.inl (k, s)} : Finset (LV n)) = if s = t then 1 else 0 := by
  have := cnt_insert_same s k (∅ : Finset (LV n)) (by simp)
  by_cases h : s = t
  · subst h; simpa [cnt_empty] using this
  · simpa [cnt_empty, h] using cnt_insert_other s t h k (∅ : Finset (LV n))
lemma hb_single_clique (p : Fin n × Bool) (t : Bool) : hb t ({Sum.inl p} : Finset (LV n)) = 0 := by simp [hb]
lemma cnt_single_hub (s t : Bool) : cnt t ({Sum.inr s} : Finset (LV n)) = 0 := by simp [cnt]
lemma hb_single_hub (s t : Bool) : hb t ({Sum.inr s} : Finset (LV n)) = if s = t then 1 else 0 := by
  unfold hb; by_cases h : s = t <;> simp [h, eq_comm]

/-- **Reduction for ℓ-graphs.**  A lumped certificate `P` (a function of the type
`(cA, cB, hA, hB)`) satisfying the lumped supersolution inequality at every transient type,
`P(0,0,0,0) = 0`, `P(n,n,1,1) ≥ 0` and `n (P(1,0,0,0) + P(0,1,0,0)) + P(0,0,1,0) + P(0,0,0,1) < 0`,
proves `Φ_ℓ(r) < Φ₀(r)`. -/
theorem suppression_of_lumped_cert (hn : 2 ≤ n) {r : K} (hr : 1 < r) {x : Finset (LV n) → K}
    (hx : (G n).IsFixation r x) (P : ℕ → ℕ → ℕ → ℕ → K)
    (hP0 : P 0 0 0 0 = 0) (hP1 : 0 ≤ P n n 1 1)
    (hcert : ∀ cA cB hA hB : ℕ, cA ≤ n → cB ≤ n → hA ≤ 1 → hB ≤ 1 →
      ¬ (cA = 0 ∧ cB = 0 ∧ hA = 0 ∧ hB = 0) → ¬ (cA = n ∧ cB = n ∧ hA = 1 ∧ hB = 1) →
      LG n r (fun a b c d => (r⁻¹) ^ (a + b + c + d) * P a b c d) cA cB hA hB ≤
        -((r⁻¹) ^ (cA + cB + hA + hB)) * (((cA : K) + cB) * (1 - ((2 * (n : K) - 1) * iC n + iH n))
          + ((hA : K) + hB) * (1 - ((n : K) * iC n + iH n))))
    (hneg : (n : K) * (P 1 0 0 0 + P 0 1 0 0) + P 0 0 1 0 + P 0 0 0 1 < 0) :
    (∑ v, x {v}) / ((2 * n + 2 : ℕ) : K) < FGraph.phi0 r (2 * n + 2) := by
  have hn1 : 1 ≤ n := by omega
  set F : ℕ → ℕ → ℕ → ℕ → K := fun a b c d => (r⁻¹) ^ (a + b + c + d) * P a b c d
  set ψ : Finset (LV n) → K := fun T => F (cnt false T) (cnt true T) (hb false T) (hb true T)
  have hcardV : Fintype.card (LV n) = 2 * n + 2 := card_LV
  rw [← hcardV]
  have hmp : ∀ T : Finset (LV n), FGraph.mpot r T = (r⁻¹) ^ (cnt false T + cnt true T + hb false T + hb true T) := by
    intro T; unfold FGraph.mpot; rw [card_ty]
  refine (G n).suppression_of_certificate (deg_ne_zero hn1) (fun S h1 h2 => connected S h1 h2)
    (by rw [hcardV]; omega) hr hx ψ ?_ ?_ ?_ ?_
  · simp [ψ, F, cnt_empty, hb_empty, hP0]
  · simp only [ψ, F, cnt_univ, hb_univ]; positivity
  · intro S hS hU
    have hl := gen_lump r F S
    rw [show (fun T => F (cnt false T) (cnt true T) (hb false T) (hb true T)) = ψ from rfl] at hl
    rw [hl, hmp, theta_ty hn1]
    apply hcert _ _ _ _ (cnt_le _ _) (cnt_le _ _) (hb_le _ _) (hb_le _ _)
    · rintro ⟨h1, h2, h3, h4⟩; apply hS
      have : S.card = 0 := by rw [card_ty]; omega
      exact card_eq_zero.mp this
    · rintro ⟨h1, h2, h3, h4⟩; apply hU
      have : S.card = Fintype.card (LV n) := by rw [card_ty, hcardV]; omega
      exact eq_univ_of_card S this
  · rw [sum_LV]
    simp only [ψ, F, cnt_single_clique, hb_single_clique, cnt_single_hub, hb_single_hub]
    simp
    have : (r⁻¹) * ((n : K) * (P 1 0 0 0 + P 0 1 0 0) + P 0 0 1 0 + P 0 0 0 1) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr (by linarith)) hneg
    linarith [this]

end final

end EllGraph

