import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Statements.«ell-graph-suppressors-moran-bd»
section
open Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace BdMoran
structure FGraph (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → Prop
  dec : DecidableRel adj
  symm : ∀ u v, adj u v → adj v u
  irrefl : ∀ v, ¬ adj v v
attribute [instance] FGraph.dec
namespace FGraph
def deg {V : Type*} [Fintype V] [DecidableEq V] (G : FGraph V) (v : V) : ℕ := (univ.filter (G.adj v)).card
def invd {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (u : V) : K := ((G.deg u : ℕ) : K)⁻¹
def temp {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (v : V) : K := ∑ u, if G.adj v u then G.invd u else 0
def rate {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (r : K) (S : Finset V) (v : V) : K :=
  if v ∈ S then ∑ u, (if G.adj v u ∧ u ∉ S then G.invd u else 0)
  else r * ∑ u, (if G.adj v u ∧ u ∈ S then G.invd u else 0)
def flip {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (v : V) : Finset V := if v ∈ S then S.erase v else insert v S
def gen {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (r : K) (f : Finset V → K) (S : Finset V) : K :=
  ∑ v, G.rate r S v * (f (flip S v) - f S)
def mpot {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (S : Finset V) : K := (r⁻¹) ^ S.card
lemma rate_nonneg {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) {r : K} (hr : 0 ≤ r) (S : Finset V) (v : V) : 0 ≤ G.rate r S v := by
  unfold rate
  have hi : ∀ u, (0:K) ≤ G.invd u := fun u => by unfold invd; positivity
  split_ifs
  · exact sum_nonneg fun u _ => by split_ifs <;> simp [hi]
  · exact mul_nonneg hr (sum_nonneg fun u _ => by split_ifs <;> simp [hi])
lemma mpot_flip {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : K} (hr : r ≠ 0) (S : Finset V) (v : V) :
    mpot r (flip S v) = mpot r S * (if v ∈ S then r else r⁻¹) := by
  unfold mpot flip
  by_cases hv : v ∈ S
  · simp only [hv, if_true]
    have hc : (S.erase v).card + 1 = S.card := card_erase_add_one hv
    rw [← hc, pow_succ, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  · simp only [hv, if_false, card_insert_of_notMem hv, pow_succ]
lemma deg_cast {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (u : V) : ((G.deg u : ℕ) : K) = ∑ v, if G.adj u v then (1:K) else 0 := by
  unfold deg; rw [sum_boole]
lemma flux_identity {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (hdeg : ∀ u, G.deg u ≠ 0) (S : Finset V) :
    (∑ v, ∑ u, (if v ∈ S ∧ G.adj v u ∧ u ∉ S then G.invd u else (0:K)))
      - (∑ v, ∑ u, (if v ∉ S ∧ G.adj v u ∧ u ∈ S then G.invd u else (0:K)))
      = (∑ v ∈ S, G.temp v) - (S.card : K) := by
  classical
  have hT : (∑ v ∈ S, G.temp v) = (∑ v, ∑ u, (if v ∈ S ∧ G.adj v u ∧ u ∉ S then G.invd u else (0:K)))
      + ∑ v, ∑ u, (if v ∈ S ∧ G.adj v u ∧ u ∈ S then G.invd u else (0:K)) := by
    rw [← sum_add_distrib, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
    have h2 : ∑ x ∈ univ.filter (fun x => ¬ x ∈ S), (∑ u, (if x ∈ S ∧ G.adj x u ∧ u ∉ S then G.invd u else (0:K))
        + ∑ u, (if x ∈ S ∧ G.adj x u ∧ u ∈ S then G.invd u else (0:K))) = 0 := by
      apply sum_eq_zero; intro x hx; simp at hx; simp [hx]
    rw [h2, add_zero, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro v hv
    unfold temp; rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    by_cases hu : u ∈ S <;> by_cases ha : G.adj v u <;> simp [hu, ha, hv]
  have hS : (S.card : K) = (∑ v, ∑ u, (if v ∈ S ∧ G.adj v u ∧ u ∈ S then G.invd u else (0:K)))
      + ∑ v, ∑ u, (if v ∉ S ∧ G.adj v u ∧ u ∈ S then G.invd u else (0:K)) := by
    rw [sum_comm, sum_comm (f := fun v u => if v ∉ S ∧ G.adj v u ∧ u ∈ S then G.invd u else (0:K)),
      ← sum_add_distrib]
    rw [card_eq_sum_ones, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
    have h2 : ∑ x ∈ univ.filter (fun x => ¬ x ∈ S), (∑ y, (if y ∈ S ∧ G.adj y x ∧ x ∈ S then G.invd x else (0:K))
        + ∑ y, (if y ∉ S ∧ G.adj y x ∧ x ∈ S then G.invd x else (0:K))) = 0 := by
      apply sum_eq_zero; intro x hx; simp at hx; simp [hx]
    rw [h2, add_zero, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro u hu
    rw [← sum_add_distrib]
    have : ∀ y, ((if y ∈ S ∧ G.adj y u ∧ u ∈ S then G.invd u else (0:K))
        + (if y ∉ S ∧ G.adj y u ∧ u ∈ S then G.invd u else (0:K))) = G.invd u * (if G.adj u y then 1 else 0) := by
      intro y
      have hs : G.adj y u ↔ G.adj u y := ⟨G.symm y u, G.symm u y⟩
      by_cases hy : y ∈ S <;> by_cases ha : G.adj u y <;> simp [hy, ha, hu, hs]
    rw [sum_congr rfl (fun y _ => this y), ← mul_sum, ← deg_cast]
    unfold invd; push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast hdeg u)]
  rw [hT, hS]; ring
theorem gen_mpot {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (hdeg : ∀ u, G.deg u ≠ 0) {r : K} (hr : r ≠ 0) (S : Finset V) :
    G.gen r (mpot r) S = -(r - 1) * mpot r S * ∑ v ∈ S, (1 - G.temp v) := by
  unfold gen
  have step : ∀ v, G.rate r S v * (mpot r (flip S v) - mpot r S)
      = mpot r S * (r - 1) * ((∑ u, (if v ∈ S ∧ G.adj v u ∧ u ∉ S then G.invd u else (0:K)))
          - ∑ u, (if v ∉ S ∧ G.adj v u ∧ u ∈ S then G.invd u else (0:K))) := by
    intro v; rw [mpot_flip hr]; unfold rate
    by_cases hv : v ∈ S
    · simp only [hv, if_true, true_and, not_true_eq_false, false_and, if_false, sum_const_zero, sub_zero]
      ring
    · simp only [hv, if_false, false_and, if_false, sum_const_zero, not_false_eq_true, true_and]
      field_simp; ring
  rw [sum_congr rfl (fun v _ => step v), ← mul_sum, sum_sub_distrib, flux_identity G hdeg S]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
lemma gen_affine {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (r a b c : K) (f g : Finset V → K) (S : Finset V) :
    G.gen r (fun T => a * f T + b * g T + c) S = a * G.gen r f S + b * G.gen r g S := by
  unfold gen; rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro v _; ring
lemma mpot_empty {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) : mpot r (∅ : Finset V) = 1 := by simp [mpot]
theorem min_principle {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) {r : K} (hr : 0 < r)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ v ∉ S, ∃ u ∈ S, G.adj v u)
    (f : Finset V → K) (hsup : ∀ S : Finset V, S ≠ ∅ → S ≠ univ → G.gen r f S ≤ 0)
    (h0 : 0 ≤ f ∅) (h1 : 0 ≤ f univ) : ∀ S, 0 ≤ f S := by
  classical
  by_contra hneg; push_neg at hneg
  obtain ⟨S1, hS1⟩ := hneg
  obtain ⟨Sm, -, hSm⟩ := exists_min_image (univ : Finset (Finset V)) f ⟨S1, mem_univ _⟩
  set m := f Sm with hm
  have hmneg : m < 0 := lt_of_le_of_lt (hSm S1 (mem_univ _)) hS1
  obtain ⟨S0, hS0mem, hS0max⟩ := exists_max_image (univ.filter (fun T => f T = m)) card
    ⟨Sm, by simp [hm]⟩
  have hfS0 : f S0 = m := by simpa using hS0mem
  have hne : S0 ≠ ∅ := by intro h; rw [h] at hfS0; linarith
  have hnu : S0 ≠ univ := by intro h; rw [h] at hfS0; linarith
  have hnonempty : S0.Nonempty := nonempty_iff_ne_empty.mpr hne
  obtain ⟨v, hv, u, hu, hvu⟩ := hconn S0 hnonempty hnu
  have hterm : ∀ w, 0 ≤ G.rate r S0 w * (f (flip S0 w) - f S0) := fun w =>
    mul_nonneg (G.rate_nonneg hr.le S0 w) (by rw [hfS0]; linarith [hSm (flip S0 w) (mem_univ _)])
  have hsum : G.gen r f S0 = 0 := le_antisymm (hsup S0 hne hnu) (sum_nonneg fun w _ => hterm w)
  have hzero : G.rate r S0 v * (f (flip S0 v) - f S0) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun w _ => hterm w)).mp hsum v (mem_univ _)
  have hinvpos : ∀ w, (0:K) ≤ G.invd w := fun w => by unfold invd; positivity
  have hdegu : 0 < G.deg u := by
    unfold deg; apply card_pos.mpr; exact ⟨v, by simp [G.symm v u hvu]⟩
  have hrate : 0 < G.rate r S0 v := by
    unfold rate; simp only [hv, if_false]
    apply mul_pos hr
    have hle : (if G.adj v u ∧ u ∈ S0 then G.invd u else 0) ≤ ∑ w, (if G.adj v w ∧ w ∈ S0 then G.invd w else (0:K)) :=
      single_le_sum (f := fun w => if G.adj v w ∧ w ∈ S0 then G.invd w else (0:K))
        (fun w _ => by split_ifs <;> simp [hinvpos]) (mem_univ u)
    have : (0:K) < G.invd u := by unfold invd; have : (0:K) < (G.deg u : K) := by exact_mod_cast hdegu
                                  positivity
    simp only [hvu, hu, and_self, if_true] at hle; linarith
  have hflip : f (flip S0 v) = m := by
    have := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hrate); rw [hfS0] at this; linarith
  have hcard := hS0max (flip S0 v) (by simp [hflip])
  unfold flip at hcard; simp only [hv, if_false, card_insert_of_notMem hv] at hcard; omega
def IsFixation {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (r : K) (x : Finset V → K) : Prop :=
  x ∅ = 0 ∧ x univ = 1 ∧ ∀ S : Finset V, S ≠ ∅ → S ≠ univ → G.gen r x S = 0
theorem fixation_unique {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) {r : K} (hr : 0 < r)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ v ∉ S, ∃ u ∈ S, G.adj v u)
    {x y : Finset V → K} (hx : G.IsFixation r x) (hy : G.IsFixation r y) : x = y := by
  funext S
  have h1 := G.min_principle hr hconn (fun T => 1 * x T + (-1) * y T + 0)
    (fun T h0 h1 => by rw [gen_affine, hx.2.2 T h0 h1, hy.2.2 T h0 h1]; ring_nf; rfl)
    (by simp [hx.1, hy.1]) (by simp [hx.2.1, hy.2.1]) S
  have h2 := G.min_principle hr hconn (fun T => (-1) * x T + 1 * y T + 0)
    (fun T h0 h1 => by rw [gen_affine, hx.2.2 T h0 h1, hy.2.2 T h0 h1]; ring_nf; rfl)
    (by simp [hx.1, hy.1]) (by simp [hx.2.1, hy.2.1]) S
  simp at h1 h2; linarith
theorem certificate_bound {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (hdeg : ∀ u, G.deg u ≠ 0)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ v ∉ S, ∃ u ∈ S, G.adj v u)
    {r : K} (hr : 1 < r) {x : Finset V → K} (hx : G.IsFixation r x) (ψ : Finset V → K)
    (hψ0 : ψ ∅ = 0) (hψ1 : 0 ≤ ψ univ)
    (hcert : ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      G.gen r ψ S ≤ -(mpot r S) * ∑ v ∈ S, (1 - G.temp v)) (S : Finset V) :
    (1 - mpot r (univ : Finset V)) * x S ≤ (r - 1) * ψ S - mpot r S + 1 := by
  have hr0 : (0:K) < r := by linarith
  set c := 1 - mpot r (univ : Finset V)
  have key := G.min_principle hr0 hconn
    (fun T => (r - 1) * ψ T + (-1) * mpot r T + ((-c) * x T + 1))
    (by
      intro T h0 h1
      have e1 : G.gen r (fun T => (r - 1) * ψ T + (-1) * mpot r T + ((-c) * x T + 1)) T
          = (r - 1) * G.gen r ψ T + (-1) * G.gen r (mpot r) T + (-c) * G.gen r x T := by
        unfold gen
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro v _; ring
      rw [e1, hx.2.2 T h0 h1, gen_mpot G hdeg (ne_of_gt hr0)]
      have := hcert T h0 h1
      nlinarith [this])
    (by simp [hψ0, mpot_empty, hx.1])
    (by simp only [hx.2.1, c]; nlinarith [hψ1]) S
  have := key; simp only [c] at this ⊢; linarith
def phi0 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (N : ℕ) : K := (1 - r⁻¹) / (1 - r⁻¹ ^ N)
theorem suppression_of_certificate {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : FGraph V) (hdeg : ∀ u, G.deg u ≠ 0)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ v ∉ S, ∃ u ∈ S, G.adj v u)
    (hV : 0 < Fintype.card V)
    {r : K} (hr : 1 < r) {x : Finset V → K} (hx : G.IsFixation r x) (ψ : Finset V → K)
    (hψ0 : ψ ∅ = 0) (hψ1 : 0 ≤ ψ univ)
    (hcert : ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      G.gen r ψ S ≤ -(mpot r S) * ∑ v ∈ S, (1 - G.temp v))
    (hneg : ∑ v, ψ {v} < 0) :
    (∑ v, x {v}) / (Fintype.card V : K) < phi0 r (Fintype.card V) := by
  have hr0 : (0:K) < r := by linarith
  set N := Fintype.card V
  have hq : mpot r (univ : Finset V) = r⁻¹ ^ N := by simp [mpot, N, card_univ]
  have hinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hinv0 : 0 < r⁻¹ := inv_pos.mpr hr0
  have hqlt : r⁻¹ ^ N < 1 := pow_lt_one₀ hinv0.le hinv (by omega)
  have hb : ∀ v, (1 - r⁻¹ ^ N) * x {v} ≤ (r - 1) * ψ {v} - r⁻¹ + 1 := by
    intro v; have := G.certificate_bound hdeg hconn hr hx ψ hψ0 hψ1 hcert {v}
    rw [hq] at this; simpa [mpot] using this
  have hsum : (1 - r⁻¹ ^ N) * ∑ v, x {v} ≤ (r - 1) * ∑ v, ψ {v} + (N : K) * (1 - r⁻¹) := by
    rw [mul_sum, mul_sum]
    have : (N : K) * (1 - r⁻¹) = ∑ _v : V, (1 - r⁻¹) := by simp [N, card_univ]; ring
    rw [this, ← sum_add_distrib]; exact sum_le_sum fun v _ => by linarith [hb v]
  have hNpos : (0:K) < N := by exact_mod_cast hV
  have h1 : (1 - r⁻¹ ^ N) * ∑ v, x {v} < (N : K) * (1 - r⁻¹) := by
    have : (r - 1) * ∑ v, ψ {v} < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  unfold phi0
  rw [div_lt_div_iff₀ hNpos (by linarith)]
  linarith [mul_comm (1 - r⁻¹ ^ N) (∑ v, x {v})]
end FGraph
end BdMoran
end
section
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
@[simp] lemma adj_cc {n : ℕ} (p q : Fin n × Bool) : (G n).adj (.inl p) (.inl q) ↔ p ≠ q := by simp [G, adjB]
@[simp] lemma adj_ch {n : ℕ} (p : Fin n × Bool) (h : Bool) : (G n).adj (.inl p) (.inr h) ↔ p.2 = h := by simp [G, adjB]
@[simp] lemma adj_hc {n : ℕ} (h : Bool) (q : Fin n × Bool) : (G n).adj (.inr h) (.inl q) ↔ q.2 = h := by simp [G, adjB]
@[simp] lemma adj_hh {n : ℕ} (h h' : Bool) : (G n).adj (.inr h) (.inr h') ↔ h ≠ h' := by simp [G, adjB]
lemma sum_LV {n : ℕ} {M : Type*} [AddCommMonoid M] (f : LV n → M) :
    ∑ v, f v = (∑ k : Fin n, f (.inl (k, false))) + (∑ k : Fin n, f (.inl (k, true)))
      + f (.inr false) + f (.inr true) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [sum_add_distrib]; ac_rfl
lemma count_ne {n : ℕ} (s : Bool) (p : Fin n × Bool) :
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
lemma deg_clique {n : ℕ} (p : Fin n × Bool) : (G n).deg (.inl p) = 2 * n := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact p.1.elim0)
  unfold FGraph.deg; rw [card_filter, sum_LV]
  simp only [G, adjB, decide_eq_true_eq, ne_comm (a := p)]
  rw [count_ne, count_ne]
  cases hp : p.2 <;> simp <;> omega
lemma deg_hub {n : ℕ} (h : Bool) : (G n).deg (.inr h) = n + 1 := by
  unfold FGraph.deg; rw [card_filter, sum_LV]
  simp only [G, adjB, decide_eq_true_eq]
  cases h <;> simp
lemma invd_clique {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p : Fin n × Bool) : (G n).invd (.inl p) = ((2 * n : ℕ) : K)⁻¹ := by
  simp [FGraph.invd, deg_clique]
lemma invd_hub {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (h : Bool) : (G n).invd (.inr h) = ((n + 1 : ℕ) : K)⁻¹ := by
  simp [FGraph.invd, deg_hub]
lemma deg_ne_zero {n : ℕ} (hn : 1 ≤ n) (v : LV n) : (G n).deg v ≠ 0 := by
  cases v with
  | inl p => rw [deg_clique]; omega
  | inr h => rw [deg_hub]; omega
def cnt {n : ℕ} (s : Bool) (S : Finset (LV n)) : ℕ := ∑ k : Fin n, if (Sum.inl (k, s) : LV n) ∈ S then 1 else 0
def hb {n : ℕ} (s : Bool) (S : Finset (LV n)) : ℕ := if (Sum.inr s : LV n) ∈ S then 1 else 0
lemma cnt_le {n : ℕ} (s : Bool) (S : Finset (LV n)) : cnt s S ≤ n := by
  unfold cnt
  calc (∑ k : Fin n, if (Sum.inl (k, s) : LV n) ∈ S then 1 else 0) ≤ ∑ _k : Fin n, 1 :=
        sum_le_sum fun k _ => by split_ifs <;> simp
    _ = n := by simp
lemma hb_le {n : ℕ} (s : Bool) (S : Finset (LV n)) : hb s S ≤ 1 := by unfold hb; split_ifs <;> simp
lemma cnt_insert_same {n : ℕ} (s : Bool) (k : Fin n) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∉ S) :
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
lemma cnt_erase_same {n : ℕ} (s : Bool) (k : Fin n) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∈ S) :
    cnt s (S.erase (Sum.inl (k, s))) + 1 = cnt s S := by
  have h' : (Sum.inl (k, s) : LV n) ∉ S.erase (Sum.inl (k, s)) := by simp
  rw [← cnt_insert_same s k _ h', insert_erase h]
lemma cnt_insert_other {n : ℕ} (s t : Bool) (hst : s ≠ t) (k : Fin n) (S : Finset (LV n)) :
    cnt t (insert (Sum.inl (k, s)) S) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _
  have : ((Sum.inl (k', t) : LV n) ∈ insert (Sum.inl (k, s)) S ↔ (Sum.inl (k', t) : LV n) ∈ S) := by
    simp only [mem_insert, Sum.inl.injEq, Prod.mk.injEq]; constructor
    · rintro (⟨-, h1⟩ | h1); exact absurd h1.symm hst; exact h1
    · intro h1; exact Or.inr h1
  rw [if_congr this rfl rfl]
lemma cnt_erase_other {n : ℕ} (s t : Bool) (hst : s ≠ t) (k : Fin n) (S : Finset (LV n)) :
    cnt t (S.erase (Sum.inl (k, s))) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _
  have : ((Sum.inl (k', t) : LV n) ∈ S.erase (Sum.inl (k, s)) ↔ (Sum.inl (k', t) : LV n) ∈ S) := by
    simp only [mem_erase, ne_eq, Sum.inl.injEq, Prod.mk.injEq]; constructor
    · exact fun h1 => h1.2
    · intro h1; exact ⟨fun h2 => hst h2.2.symm, h1⟩
  rw [if_congr this rfl rfl]
lemma cnt_insert_hub {n : ℕ} (s t : Bool) (S : Finset (LV n)) : cnt t (insert (Sum.inr s) S) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _; simp
lemma cnt_erase_hub {n : ℕ} (s t : Bool) (S : Finset (LV n)) : cnt t (S.erase (Sum.inr s)) = cnt t S := by
  unfold cnt; apply sum_congr rfl; intro k' _; simp
lemma hb_insert_clique {n : ℕ} (p : Fin n × Bool) (t : Bool) (S : Finset (LV n)) : hb t (insert (Sum.inl p) S) = hb t S := by
  unfold hb; simp
lemma hb_erase_clique {n : ℕ} (p : Fin n × Bool) (t : Bool) (S : Finset (LV n)) : hb t (S.erase (Sum.inl p)) = hb t S := by
  unfold hb; simp
lemma hb_insert_same {n : ℕ} (s : Bool) (S : Finset (LV n)) : hb s (insert (Sum.inr s) S) = 1 := by unfold hb; simp
lemma hb_erase_same {n : ℕ} (s : Bool) (S : Finset (LV n)) : hb s (S.erase (Sum.inr s)) = 0 := by unfold hb; simp
lemma hb_insert_other {n : ℕ} (s t : Bool) (h : s ≠ t) (S : Finset (LV n)) : hb t (insert (Sum.inr s) S) = hb t S := by
  unfold hb; simp [Ne.symm h]
lemma hb_erase_other {n : ℕ} (s t : Bool) (h : s ≠ t) (S : Finset (LV n)) : hb t (S.erase (Sum.inr s)) = hb t S := by
  unfold hb; simp [Ne.symm h]
section rates
abbrev iC {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) : K := ((2 * n : ℕ) : K)⁻¹
abbrev iH {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) : K := ((n + 1 : ℕ) : K)⁻¹
lemma sum_mem {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (t : Bool) (S : Finset (LV n)) (c : K) :
    (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∈ S then c else 0) = (cnt t S : K) * c := by
  unfold cnt; push_cast; rw [sum_mul]; apply sum_congr rfl; intro k _; split_ifs <;> simp
lemma sum_nmem {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (t : Bool) (S : Finset (LV n)) (c : K) :
    (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∉ S then c else 0) = ((n - cnt t S : ℕ) : K) * c := by
  have h1 := sum_mem t S c
  have h2 : (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∈ S then c else 0)
      + (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∉ S then c else 0) = (n : K) * c := by
    rw [← sum_add_distrib]; rw [show (n : K) * c = ∑ _k : Fin n, c by simp]
    apply sum_congr rfl; intro k _; split_ifs <;> simp_all
  rw [Nat.cast_sub (cnt_le t S)]; linear_combination h2 - h1
lemma rate_clique_out {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (k : Fin n) (s : Bool) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∉ S) :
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
lemma rate_clique_in {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (k : Fin n) (s : Bool) (S : Finset (LV n)) (h : (Sum.inl (k, s) : LV n) ∈ S) :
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
lemma rate_hub_out {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (s : Bool) (S : Finset (LV n)) (h : (Sum.inr s : LV n) ∉ S) :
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
lemma rate_hub_in {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (s : Bool) (S : Finset (LV n)) (h : (Sum.inr s : LV n) ∈ S) :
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
section lumping
def LG {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) (r : K) (F : ℕ → ℕ → ℕ → ℕ → K) (cA cB hA hB : ℕ) : K :=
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
lemma sum_ite_mem {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (t : Bool) (S : Finset (LV n)) (X Y : K) :
    (∑ k : Fin n, if (Sum.inl (k, t) : LV n) ∈ S then X else Y) = (cnt t S : K) * X + ((n - cnt t S : ℕ) : K) * Y := by
  rw [← sum_mem, ← sum_nmem, ← sum_add_distrib]; apply sum_congr rfl; intro k _; split_ifs <;> simp_all
theorem gen_lump {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (F : ℕ → ℕ → ℕ → ℕ → K) (S : Finset (LV n)) :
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
section misc
lemma card_LV {n : ℕ} : Fintype.card (LV n) = 2 * n + 2 := by simp [LV]; ring
lemma count_neK {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Bool) (p : Fin n × Bool) (c : K) :
    (∑ k : Fin n, if p ≠ (k, s) then c else 0) = ((if s = p.2 then n - 1 else n : ℕ) : K) * c := by
  rw [← count_ne s p, Nat.cast_sum, sum_mul]
  apply sum_congr rfl; intro k _
  by_cases hk : (k, s) = p
  · have : ¬ p ≠ (k, s) := by rw [hk]; simp
    simp [hk]
  · have : p ≠ (k, s) := fun h => hk h.symm
    simp [hk, this]
lemma temp_clique {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (hn : 1 ≤ n) (p : Fin n × Bool) :
    (G n).temp (.inl p) = (2 * (n : K) - 1) * iC n + iH n := by
  unfold FGraph.temp; rw [sum_LV]; simp only [adj_cc, adj_ch, invd_clique, invd_hub]
  rw [count_neK, count_neK]
  have hn0 : (n : K) ≠ 0 := by have : (0:K) < n := by exact_mod_cast hn
                               exact ne_of_gt this
  have hn1 : (n : K) + 1 ≠ 0 := by positivity
  cases hp : p.2 <;> simp [hp, Nat.cast_sub hn, iC, iH] <;> push_cast <;> field_simp <;> ring
lemma temp_hub {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (h : Bool) : (G n).temp (.inr h) = (n : K) * iC n + iH n := by
  unfold FGraph.temp; rw [sum_LV]; simp only [adj_hc, adj_hh, invd_clique, invd_hub]
  cases h <;> simp [iC, iH, sum_const, card_univ] <;> ring
lemma card_ty {n : ℕ} (S : Finset (LV n)) : S.card = cnt false S + cnt true S + hb false S + hb true S := by
  have : S.card = ∑ v : LV n, if v ∈ S then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [this, sum_LV]; rfl
end misc
section main
lemma theta_ty {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (hn : 1 ≤ n) (S : Finset (LV n)) :
    ∑ v ∈ S, (1 - (G n).temp v) =
      ((cnt false S : K) + cnt true S) * (1 - ((2 * (n : K) - 1) * iC n + iH n))
      + ((hb false S : K) + hb true S) * (1 - ((n : K) * iC n + iH n)) := by
  have h1 : ∑ v ∈ S, (1 - (G n).temp (K := K) v) = ∑ v : LV n, if v ∈ S then (1 - (G n).temp (K := K) v) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h1, sum_LV]
  simp only [temp_clique hn, temp_hub]
  rw [sum_mem, sum_mem]; unfold hb
  by_cases ha : (Sum.inr false : LV n) ∈ S <;> by_cases hb' : (Sum.inr true : LV n) ∈ S <;> simp [ha, hb'] <;> ring
lemma connected {n : ℕ} (S : Finset (LV n)) (hne : S.Nonempty) (hnu : S ≠ univ) :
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
lemma cnt_empty {n : ℕ} (s : Bool) : cnt s (∅ : Finset (LV n)) = 0 := by simp [cnt]
lemma hb_empty {n : ℕ} (s : Bool) : hb s (∅ : Finset (LV n)) = 0 := by simp [hb]
lemma cnt_univ {n : ℕ} (s : Bool) : cnt s (univ : Finset (LV n)) = n := by simp [cnt]
lemma hb_univ {n : ℕ} (s : Bool) : hb s (univ : Finset (LV n)) = 1 := by simp [hb]
lemma cnt_single_clique {n : ℕ} (s t : Bool) (k : Fin n) : cnt t ({Sum.inl (k, s)} : Finset (LV n)) = if s = t then 1 else 0 := by
  have := cnt_insert_same s k (∅ : Finset (LV n)) (by simp)
  by_cases h : s = t
  · subst h; simpa [cnt_empty] using this
  · simpa [cnt_empty, h] using cnt_insert_other s t h k (∅ : Finset (LV n))
lemma hb_single_clique {n : ℕ} (p : Fin n × Bool) (t : Bool) : hb t ({Sum.inl p} : Finset (LV n)) = 0 := by simp [hb]
lemma cnt_single_hub {n : ℕ} (s t : Bool) : cnt t ({Sum.inr s} : Finset (LV n)) = 0 := by simp [cnt]
lemma hb_single_hub {n : ℕ} (s t : Bool) : hb t ({Sum.inr s} : Finset (LV n)) = if s = t then 1 else 0 := by
  unfold hb; by_cases h : s = t <;> simp [h, eq_comm]
theorem suppression_of_lumped_cert {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (hn : 2 ≤ n) {r : K} (hr : 1 < r) {x : Finset (LV n) → K}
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

end
section
open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false
namespace EllGraph
def resChain {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) (r : K) (P : ℕ → ℕ → ℕ → ℕ → K) (i j a b : ℕ) : K :=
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
lemma downA_aux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : K} (hr : r ≠ 0) (c b x y : ℕ) (X Q R : K) :
    (c : K) * X * ((r⁻¹) ^ (c - 1 + b + x + y) * Q - (r⁻¹) ^ (c + b + x + y) * R)
      = (c : K) * X * ((r⁻¹) ^ (c + b + x + y) * (r * Q - R)) := by
  rcases c with _ | k
  · simp
  · have : k + 1 - 1 + b + x + y = k + b + x + y := by omega
    rw [this, show k + 1 + b + x + y = (k + b + x + y) + 1 by omega, pow_succ]
    field_simp
lemma downB_aux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : K} (hr : r ≠ 0) (a c x y : ℕ) (X Q R : K) :
    (c : K) * X * ((r⁻¹) ^ (a + (c - 1) + x + y) * Q - (r⁻¹) ^ (a + c + x + y) * R)
      = (c : K) * X * ((r⁻¹) ^ (a + c + x + y) * (r * Q - R)) := by
  rcases c with _ | k
  · simp
  · have : a + (k + 1 - 1) + x + y = a + k + x + y := by omega
    rw [this, show a + (k + 1) + x + y = (a + k + x + y) + 1 by omega, pow_succ]
    field_simp
set_option maxHeartbeats 4000000 in
theorem lumped_of_resChain {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ} (hn : 2 ≤ n) {r : K} (hr : 0 < r) (Pc : ℕ → ℕ → ℕ → ℕ → K)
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
theorem resChain_swap {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) (r : K) (Pc : ℕ → ℕ → ℕ → ℕ → K) (hs : ∀ i j a b, Pc i j a b = Pc j i b a)
    (i j a b : ℕ) : resChain n r Pc j i b a = resChain n r Pc i j a b := by
  unfold resChain
  simp only []
  rw [hs j i b a, hs (j + 1) i b a, hs j (i + 1) b a, hs j i 1 a, hs j i b 1, hs (j - 1) i b a, hs j (i - 1) b a,
    hs j i 0 a, hs j i b 0]
  split_ifs <;> ring
end EllGraph
end
section
namespace PC
structure Bx where
  a : ℤ
  b : ℤ
  q : ℤ
  d : ℕ
deriving Inhabited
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
open Coef
def padd {R : Type} [Coef R] : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: padd p q
def pscal {R : Type} [Coef R] (c : R) (q : List R) : List R := q.map (mul c)
def pmul {R : Type} [Coef R] : List R → List R → List R
  | [], _ => []
  | a :: p, q => padd (pscal a q) (zero :: pmul p q)
def ppow {R : Type} [Coef R] (p : List R) : ℕ → List R
  | 0 => [ofInt 1]
  | k + 1 => pmul (ppow p k) p
def hor {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) : List R → ℝ
  | [] => 0
  | c :: p => ev xs c + x * hor x xs p
@[simp] lemma hor_nil {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) : hor x xs ([] : List R) = 0 := rfl
@[simp] lemma hor_cons {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) (c : R) (p : List R) :
    hor x xs (c :: p) = ev xs c + x * hor x xs p := rfl
lemma hor_padd {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) : ∀ p q : List R, hor x xs (padd p q) = hor x xs p + hor x xs q
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, hor_padd x xs p q]; ring
lemma hor_pscal {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) (c : R) : ∀ q : List R, hor x xs (pscal c q) = ev xs c * hor x xs q
  | [] => by simp [pscal]
  | b :: q => by
    have := hor_pscal x xs c q
    simp only [pscal, List.map_cons, hor_cons, ev_mul] at *; rw [this]; ring
lemma hor_pmul {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) : ∀ p q : List R, hor x xs (pmul p q) = hor x xs p * hor x xs q
  | [], q => by simp [pmul]
  | a :: p, q => by simp [pmul, hor_padd, hor_pscal, hor_pmul x xs p q]; ring
lemma hor_ppow {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) (p : List R) : ∀ k, hor x xs (ppow p k) = (hor x xs p) ^ k
  | 0 => by simp [ppow]
  | k + 1 => by simp [ppow, hor_pmul, hor_ppow x xs p k, pow_succ]
lemma hor_nonneg {R : Type} [Coef R] {x : ℝ} (hx : 0 ≤ x) (xs : List ℝ) :
    ∀ p : List R, (∀ c ∈ p, 0 ≤ ev xs c) → 0 ≤ hor x xs p
  | [], _ => by simp
  | c :: p, h => by
    simp only [hor_cons]
    have h1 := h c (by simp)
    have h2 := hor_nonneg hx xs p (fun d hd => h d (by simp [hd]))
    positivity
lemma hor_pos {R : Type} [Coef R] {x : ℝ} (hx : 0 ≤ x) (xs : List ℝ) :
    ∀ p : List R, p ≠ [] → (∀ c ∈ p, 0 < ev xs c) → 0 < hor x xs p
  | [], h, _ => absurd rfl h
  | c :: p, _, h => by
    simp only [hor_cons]
    have h1 := h c (by simp)
    have h2 := hor_nonneg hx xs p (fun d hd => (h d (by simp [hd])).le)
    positivity
lemma hor_isZ {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) : ∀ p : List R, p.all isZ = true → hor x xs p = 0
  | [], _ => by simp
  | c :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [isZ_ev xs c h.1, hor_isZ x xs p h.2]
def ptrim {R : Type} [Coef R] : List R → List R
  | [] => []
  | c :: p => if (ptrim p).isEmpty && isZ c then [] else c :: ptrim p
lemma hor_ptrim {R : Type} [Coef R] (x : ℝ) (xs : List ℝ) : ∀ p : List R, hor x xs (ptrim p) = hor x xs p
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
def bsubAux {R : Type} [Coef R] (a b q : ℤ) (d : ℕ) : ℕ → List R → List R
  | _, [] => []
  | j, c :: p => padd (pscal c (pmul (ppow [ofInt a, ofInt b] j) (ppow [ofInt q, ofInt q] (d - j))))
      (bsubAux a b q d (j + 1) p)
def endAux {R : Type} [Coef R] (b q : ℤ) (d : ℕ) : ℕ → List R → R
  | _, [] => zero
  | j, c :: p => add (mul (ofInt (b ^ j * q ^ (d - j))) c) (endAux b q d (j + 1) p)
lemma hor_bsubAux {R : Type} [Coef R] (a b q : ℤ) (d : ℕ) (x y : ℝ) (xs : List ℝ)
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
lemma ev_endAux {R : Type} [Coef R] (b q : ℤ) (d : ℕ) (xs : List ℝ) (hq : (q : ℝ) ≠ 0) :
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
def lboxnn {R : Type} [Coef R] (Bs : List Bx) (p0 : List R) : Bool :=
  let p := ptrim p0
  match Bs with
  | [] => false
  | B :: Bs' => decide (0 < B.q) && decide (B.a < B.b) && decide (p.length ≤ B.d + 1) &&
      (bsubAux B.a B.b B.q B.d 0 p).all (boxnn Bs') && boxnn Bs' (endAux B.b B.q B.d 0 p)
def lboxpos {R : Type} [Coef R] (Bs : List Bx) (p0 : List R) : Bool :=
  let p := ptrim p0
  match Bs with
  | [] => false
  | B :: Bs' => decide (0 < B.q) && decide (B.a < B.b) && decide (p.length ≤ B.d + 1) &&
      !(bsubAux B.a B.b B.q B.d 0 p).isEmpty &&
      (bsubAux B.a B.b B.q B.d 0 p).all (boxpos Bs') && boxpos Bs' (endAux B.b B.q B.d 0 p)
lemma box_core {R : Type} [Coef R] (B : Bx) (x : ℝ) (xs : List ℝ) (p : List R) (hq : 0 < B.q) (hab : B.a < B.b)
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
instance instCoefList {R : Type} [Coef R] : Coef (List R) where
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
end Lists
end PC
end
section
open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false
namespace PC
open Coef
def sub {R : Type} [Coef R] (a b : R) : R := add a (neg b)
@[simp] lemma ev_sub {R : Type} [Coef R] (xs : List ℝ) (a b : R) : ev xs (sub a b) = ev xs a - ev xs b := by
  simp [sub]; ring
def resGH {R : Type} [Coef R] (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) : R :=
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
theorem ev_resGH {R : Type} [Coef R] (xs : List ℝ) (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R)
    (c : ℝ) (Pc : ℕ → ℕ → ℕ → ℕ → ℝ) (hP : ∀ i j a b, ev xs (P i j a b) = c * Pc i j a b)
    (hc : ev xs cD = c) (hD : ev xs rD ≠ 0) :
    ev xs (resGH n i j a b rN rD cD P) = c * ev xs rD * resChain n (ev xs rN / ev xs rD) Pc i j a b := by
  subst hc
  unfold resGH resChain
  split_ifs <;> (try subst_vars) <;> (try contradiction) <;>
    simp only [ev_sub, ev_add, ev_mul, ev_ofInt, hP, ev_zero] <;> push_cast <;> field_simp <;> ring
def quadPH {R : Type} [Coef R] (θ : ℕ → R) (X Y Z : R) (a b : ℕ) : R :=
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
noncomputable def quadR (θ : ℕ → ℝ) (x y z : ℝ) (a b : ℕ) : ℝ :=
  if a = 0 ∧ b = 0 then θ 0 * ((x + y) * z) + θ 1 * (x * x + y * y) + θ 2 * (x * y)
  else if a = 1 ∧ b = 0 then
    θ 3 * (z * z) + θ 4 * (x * z) + θ 5 * (y * z) + θ 6 * (x * x) + θ 7 * (x * y) + θ 8 * (y * y)
  else if a = 0 ∧ b = 1 then
    θ 3 * (z * z) + θ 4 * (y * z) + θ 5 * (x * z) + θ 6 * (y * y) + θ 7 * (x * y) + θ 8 * (x * x)
  else θ 9 * (z * z) + θ 10 * ((x + y) * z) + θ 11 * (x * x + y * y) + θ 12 * (x * y)
theorem ev_quadPH {R : Type} [Coef R] (xs : List ℝ) (θ : ℕ → R) (X Y Z : R) (a b : ℕ) :
    ev xs (quadPH θ X Y Z a b) = quadR (fun k => ev xs (θ k)) (ev xs X) (ev xs Y) (ev xs Z) a b := by
  unfold quadPH quadR; split_ifs <;> simp
lemma quadR_scale (θ : ℕ → ℝ) (c x y z : ℝ) (a b : ℕ) :
    quadR (fun k => c * θ k) x y z a b = c * quadR θ x y z a b := by
  unfold quadR; split_ifs <;> ring
def resUH {R : Type} [Coef R] (X Y E rN rD cD : R) (a b : ℕ) (Q : R → R → ℕ → ℕ → R) : R :=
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
theorem ev_resUH {R : Type} [Coef R] (xs : List ℝ) (X Y E rN rD cD : R) (a b : ℕ) (Q : R → R → ℕ → ℕ → R)
    (Qr : ℝ → ℝ → ℕ → ℕ → ℝ) (hQ : ∀ X Y a b, ev xs (Q X Y a b) = Qr (ev xs X) (ev xs Y) a b) :
    ev xs (resUH X Y E rN rD cD a b Q) =
      resUR (ev xs X) (ev xs Y) (ev xs E) (ev xs rN) (ev xs rD) (ev xs cD) a b Qr := by
  unfold resUH resUR
  split_ifs <;> (try subst_vars) <;> (try contradiction) <;>
    simp only [ev_sub, ev_add, ev_mul, ev_ofInt, hQ, ev_zero] <;> push_cast <;> ring
set_option maxHeartbeats 4000000 in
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
end PC
end
section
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
def ab : Ex → Ex
  | c z => c (z.natAbs : ℤ)
  | v i => v i
  | add a b => add (ab a) (ab b)
  | mul a b => mul (ab a) (ab b)
  | neg a => ab a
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
def rpow {R : Type} [Coef R] (x : R) : ℕ → R
  | 0 => ofInt 1
  | k + 1 => Coef.mul (rpow x k) x
def zp {R : Type} [Coef R] (Z : ℕ → R) : ℕ → List ℕ → List ℕ → R
  | _, [], _ => ofInt 1
  | k, D :: Ds, [] => Coef.mul (rpow (Z k) D) (zp Z (k + 1) Ds [])
  | k, D :: Ds, d :: ds => Coef.mul (rpow (Z k) (D - d)) (zp Z (k + 1) Ds ds)
def homP {R : Type} [Coef R] (U Z : ℕ → R) : Ex → List ℕ × R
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
lemma homP_fst {R : Type} [Coef R] (U Z : ℕ → R) (e : Ex) : (homP U Z e).1 = e.dg := by
  induction e <;> simp [homP, Ex.dg, *]
lemma ev_rpow {R : Type} [Coef R] (xs : List ℝ) (x : R) (k : ℕ) : ev xs (rpow x k) = (ev xs x) ^ k := by
  induction k <;> simp [rpow, *, pow_succ]
lemma rpow_real (x : ℝ) (k : ℕ) : rpow x k = x ^ k := by
  induction k <;> simp [rpow, *, pow_succ]
lemma ev_zp {R : Type} [Coef R] (xs : List ℝ) (Z : ℕ → R) : ∀ (k : ℕ) (D d : List ℕ),
    ev xs (zp Z k D d) = zp (R := ℝ) (fun i => ev xs (Z i)) k D d
  | _, [], _ => by simp [zp]
  | k, D :: Ds, [] => by
    simp only [zp, ev_mul, ev_rpow, ev_zp xs Z (k + 1) Ds [], realMul, rpow_real]
  | k, D :: Ds, d :: ds => by
    simp only [zp, ev_mul, ev_rpow, ev_zp xs Z (k + 1) Ds ds, realMul, rpow_real]
lemma ev_homP {R : Type} [Coef R] (xs : List ℝ) (U Z : ℕ → R) (e : Ex) :
    ev xs (homP U Z e).2 = (homP (R := ℝ) (fun i => ev xs (U i)) (fun i => ev xs (Z i)) e).2 := by
  induction e with
  | c z => simp [homP]
  | v i => simp [homP]
  | add a b iha ihb =>
    simp only [homP, ev_add, ev_mul, iha, ihb, ev_zp, homP_fst, realAdd, realMul]
  | mul a b iha ihb => simp only [homP, ev_mul, iha, ihb, realMul]
  | neg a iha => simp only [homP, ev_neg, iha, realNeg]
end Hom
section RealSem
noncomputable def zall (Z : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | k, D :: Ds => Z k ^ D * zall Z (k + 1) Ds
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
def Leaves (P : ℤ → Prop) : (m : ℕ) → NL m → Prop
  | 0, z => P z.z
  | m + 1, p => ∀ c ∈ p.l, Leaves P m c
def Shape : (m : ℕ) → List ℕ → NL m → Prop
  | 0, _, _ => True
  | m + 1, D, p => p.l.length ≤ D.headD 0 + 1 ∧ ∀ c ∈ p.l, Shape m D.tail c
def Dom : (m : ℕ) → NL m → NL m → Prop
  | 0, p, q => |p.z| ≤ q.z
  | m + 1, p, q => List.Forall₂ (Dom m) p.l q.l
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
section ListOps
lemma padd_length {R : Type} [Coef R] : ∀ p q : List R, (padd p q).length = max p.length q.length
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by simp [padd, padd_length p q]
lemma mem_padd {R : Type} [Coef R] {P : R → Prop} (hadd : ∀ a b, P a → P b → P (Coef.add a b)) :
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
lemma pmul_length {R : Type} [Coef R] : ∀ p q : List R, (pmul p q).length ≤ p.length + (q.length - 1)
  | [], q => by simp [pmul]
  | a :: p, q => by
    have ih := pmul_length p q
    simp only [pmul, padd_length, pscal, List.length_map, List.length_cons]
    apply max_le <;> omega
lemma mem_pmul {R : Type} [Coef R] {P : R → Prop} (hadd : ∀ a b, P a → P b → P (Coef.add a b)) (hz : P Coef.zero)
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
  have hq : ∀ i < m, 0 < (gb bx i).q ∧ (gb bx i).a < (gb bx i).b := by
    intro i hi
    have hmem : gb bx i ∈ bx := by
      simp only [gb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    simpa using hbx _ hmem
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
end
section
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
lemma mem_transient {n i j a b : ℕ} (hi : i ≤ n) (hj : j ≤ n) (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0)) (h1 : ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1)) :
    (i, j, a, b) ∈ transient n := by
  simp only [transient, List.mem_filter, List.mem_flatMap, List.mem_range, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_false_iff_not, Prod.mk.injEq]
  refine ⟨⟨i, by omega, j, by omega, ?_⟩, by tauto, by tauto⟩
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp
@[simp] lemma ev_rat (xs : List ℝ) (z : ℚ) : ev xs z = (z : ℝ) := rfl
@[simp] lemma ev_P1 (xs : List ℝ) (p : P1) : ev xs p = hor (xs.headD 0) xs.tail p := rfl
end PC
end
section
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
def th (F : FamK) (k : ℕ) : Ex := ex2 (F.N.getD k [])
def DnE (F : FamK) : Ex := ex2 F.Dn
def QE (F : FamK) : Ex := ex2 F.Q
def E (F : FamK) : Ex := if F.kind = 2 then .mul (.v 0) (.v 1) else .v 1
def rN (F : FamK) : Ex :=
  if F.kind = 0 then .add (.c F.raN) (.mul (.c F.raD) (.v 0)) else if F.kind = 1 then .add (.c 1) (.mul (.v 0) (.v 1))
  else if F.kind = 2 then .add (.c 1) (.v 0) else .c 1
def rD (F : FamK) : Ex := if F.kind = 0 then .c F.raD else if F.kind = 3 then .v 0 else .c 1
def Q4 (F : FamK) (X Y : Ex) (a b : ℕ) : Ex := quadPH F.th X Y (.c 1) a b
def B4 (F : FamK) : List Bx := [F.B1, F.B2, ⟨0, 1, 1, 0⟩, ⟨0, 1, 1, 0⟩]
def side (F : FamK) (u : Ex) : Ex := .add (.mul (.c 4) F.E) (.mul (exs (.c 1) (.mul (.c 4) F.E)) u)
def pt (F : FamK) (i : ℕ) : Ex := .mul (.c i) F.E
def resAt (F : FamK) (X Y : Ex) (a b : ℕ) : Bool := kcheck F.B4 (resUH X Y F.E F.rN F.rD F.DnE a b F.Q4)
def chkInner (F : FamK) (a b : ℕ) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    (i == 0 && j == 0 && a == 0 && b == 0) || (a == b && decide (i < j)) || F.resAt (F.pt i) (F.pt j) a b
def chkOuter (F : FamK) (a b : ℕ) : Bool :=
  if a = b then
    (if F.mode = 0 then F.resAt (F.side (.v 2)) (.v 3) a b
     else ((List.range 4).all fun j => F.resAt (F.side (.v 2)) (F.pt j) a b) && F.resAt (F.side (.v 2)) (F.side (.v 3)) a b)
  else
    (if F.mode = 0 then F.resAt (F.side (.v 2)) (.v 3) a b && F.resAt (.v 2) (F.side (.v 3)) a b
     else ((List.range 4).all fun i => F.resAt (F.pt i) (F.side (.v 3)) a b && F.resAt (F.side (.v 2)) (F.pt i) a b)
      && F.resAt (F.side (.v 2)) (F.side (.v 3)) a b)
def bnd (F : FamK) : Ex :=
  .add (.add (quadPH F.th F.E (.c 0) (.c 1) 0 0) (quadPH F.th (.c 0) F.E (.c 1) 0 0))
    (.mul F.E (.add (quadPH F.th (.c 0) (.c 0) (.c 1) 1 0) (quadPH F.th (.c 0) (.c 0) (.c 1) 0 1)))
def mono (F : FamK) : Ex := .mul (rpow (.v 0) F.k1) (rpow (.v 1) F.k2)
def bz (F : FamK) : Ex := .add F.bnd (.mul F.mono F.QE)
def twoVar (F : FamK) : List Ex := F.DnE :: F.QE :: F.E :: F.rN :: F.rD :: F.N.map ex2
def chk (F : FamK) : Bool :=
  decide (0 < F.dQ) &&
  F.twoVar.all (fun T => decide (T.dg.length ≤ 2)) &&
  kcheck [F.B1, F.B2] (exs F.DnE (.c 1)) &&
  kcheck [F.B1, F.B2] (quadPH F.th (.c 1) (.c 1) (.c 1) 1 1) &&
  kcheck [F.B1, F.B2] F.bz && kcheck [F.B1, F.B2] (.neg F.bz) &&
  kcheck [F.B1, F.B2] (exs (.mul (.c F.dQ) F.QE) (.c 1)) &&
  ([(0, 0), (1, 0), (1, 1)] : List (ℕ × ℕ)).all fun ab => F.chkInner ab.1 ab.2 && F.chkOuter ab.1 ab.2
def chkPre (F : FamK) : Bool :=
  decide (0 < F.dQ) &&
  F.twoVar.all (fun T => decide (T.dg.length ≤ 2)) &&
  kcheck [F.B1, F.B2] (exs F.DnE (.c 1)) &&
  kcheck [F.B1, F.B2] (quadPH F.th (.c 1) (.c 1) (.c 1) 1 1) &&
  kcheck [F.B1, F.B2] F.bz && kcheck [F.B1, F.B2] (.neg F.bz) &&
  kcheck [F.B1, F.B2] (exs (.mul (.c F.dQ) F.QE) (.c 1))
def chkReg (F : FamK) (a b : ℕ) : Bool := F.chkInner a b && F.chkOuter a b
theorem chk_of_parts (F : FamK) (h0 : F.chkPre = true) (h1 : F.chkReg 0 0 = true) (h2 : F.chkReg 1 0 = true)
    (h3 : F.chkReg 1 1 = true) : F.chk = true := by
  have e : F.chk = (F.chkPre && (F.chkReg 0 0 && (F.chkReg 1 0 && (F.chkReg 1 1 && true)))) := rfl
  rw [e, h0, h1, h2, h3]; rfl
end FamK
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
noncomputable def θv (F : FamK) (p1 p2 : ℝ) (k : ℕ) : ℝ := ev [p1, p2] (F.th k) / ev [p1, p2] F.DnE
noncomputable def Pcf (F : FamK) (n : ℕ) (p1 p2 : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ :=
  fun i j a b => quadR (F.θv p1 p2) ((i : ℝ) / n) ((j : ℝ) / n) 1 a b
lemma B4_in (F : FamK) {w1 w2 p1 p2 : ℝ} (hB : InBox [F.B1, F.B2] [p1, p2]) (h1 : 0 ≤ w1) (h1' : w1 ≤ 1)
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
theorem fam_sound (F : FamK) (h : F.chk = true) {p1 p2 : ℝ} (hB : InBox [F.B1, F.B2] [p1, p2]) {n : ℕ} (hn : 5 ≤ n)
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
      ·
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
end
section
open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false
noncomputable section
namespace PC
open Coef
def chainU (n0 : ℕ) : List FamK → ℚ → FamK → Bool
  | [], cur, I => decide (I.kind = 3) && I.chk && decide (I.B1.a = 0) && decide (I.B2.a = 0) &&
      decide (0 < I.B1.q) && decide (0 < I.B2.q) && decide (I.B2.q ≤ (n0 : ℤ) * I.B2.b) &&
      decide (0 < cur) && decide (1 ≤ cur * ((I.B1.b : ℚ) / I.B1.q))
  | B :: Bs, cur, I => decide (B.kind = 0) && B.chk && decide (B.B1.a = 0) && decide (B.B2.a = 0) &&
      decide (0 < B.B1.q) && decide (0 < B.B2.q) && decide (B.B2.q ≤ (n0 : ℤ) * B.B2.b) && decide (B.k1 = 0) && decide (0 < B.raD) &&
      decide ((B.raN : ℚ) / B.raD ≤ cur) && chainU n0 Bs ((B.raN : ℚ) / B.raD + (B.B1.b : ℚ) / B.B1.q) I
def chkAllU (n0 : ℕ) (W M : FamK) (Bs : List FamK) (I : FamK) : Bool :=
  decide (W.kind = 1) && W.chk && decide (W.B1.a = 0) && decide (W.B2.a = 0) &&
  decide (0 < W.B1.q) && decide (0 < W.B2.q) && decide (W.B2.q ≤ (n0 : ℤ) * W.B2.b) &&
  decide (M.kind = 2) && M.chk && decide (M.B1.a = 0) && decide (M.B2.a = 0) &&
  decide (0 < M.B1.q) && decide (0 < M.B2.q) && decide (0 < M.B2.b) &&
  decide (W.B1.q * M.B2.q ≤ W.B1.b * M.B2.b) &&
  chainU n0 Bs (1 + (M.B1.b : ℚ) / M.B1.q) I
def CertAt (n : ℕ) (r : ℝ) : Prop :=
  ∃ Pc : ℕ → ℕ → ℕ → ℕ → ℝ, Pc 0 0 0 0 = 0 ∧ 0 ≤ Pc n n 1 1 ∧
    (∀ i j a b : ℕ, i ≤ n → j ≤ n → a ≤ 1 → b ≤ 1 →
      ¬ (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) → ¬ (i = n ∧ j = n ∧ a = 1 ∧ b = 1) → 0 ≤ resChain n r Pc i j a b) ∧
    (n : ℝ) * (Pc 1 0 0 0 + Pc 0 1 0 0) + Pc 0 0 1 0 + Pc 0 0 0 1 < 0
lemma certAt_of_fam (F : FamK) (h : F.chk = true) {p1 p2 : ℝ} (hB : InBox [F.B1, F.B2] [p1, p2]) {n : ℕ}
    (hn : 5 ≤ n) (hE : ev [p1, p2] F.E = 1 / n) (hrD : 0 < ev [p1, p2] F.rD)
    (hk1 : F.k1 = 0 ∨ 0 < p1) (hk2 : F.k2 = 0 ∨ 0 < p2) {r : ℝ} (hr : ev [p1, p2] F.rN / ev [p1, p2] F.rD = r) :
    CertAt n r := by
  obtain ⟨a, b, c, d⟩ := F.fam_sound h hB hn hE hrD hk1 hk2
  rw [hr] at c
  exact ⟨_, a, b, c, d⟩
lemma box2 {B1 B2 : Bx} {p1 p2 : ℝ} (h1 : (B1.a : ℝ) / B1.q ≤ p1 ∧ p1 ≤ (B1.b : ℝ) / B1.q)
    (h2 : (B2.a : ℝ) / B2.q ≤ p2 ∧ p2 ≤ (B2.b : ℝ) / B2.q) : InBox [B1, B2] [p1, p2] := by
  simp only [InBox]; exact ⟨h1, h2, trivial⟩
lemma inv_le_box {n n0 : ℕ} (hn0 : 1 ≤ n0) (hn : n0 ≤ n) {b q : ℤ} (hq : 0 < q) (h : q ≤ (n0 : ℤ) * b) :
    1 / (n : ℝ) ≤ (b : ℝ) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (q : ℝ) ≤ n0 * b := by exact_mod_cast h
  have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0' : (1 : ℝ) ≤ n0 := by exact_mod_cast hn0
  rw [div_le_div_iff₀ (by linarith) hq']
  have hb : (0 : ℝ) ≤ b := by nlinarith
  nlinarith
lemma chain_sound (n0 : ℕ) (hn0 : 5 ≤ n0) : ∀ (Bs : List FamK) (cur : ℚ) (I : FamK), chainU n0 Bs cur I = true →
    ∀ (n : ℕ), n0 ≤ n → ∀ r : ℝ, (cur : ℝ) ≤ r → CertAt n r
  | [], cur, I, h, n, hn, r, hr => by
    simp only [chainU, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨hk, hc, ha1, ha2, hq1, hq2, hb2, hcur, hcov⟩ := h
    have hcur' : (0 : ℝ) < cur := by exact_mod_cast hcur
    have hr0 : 0 < r := lt_of_lt_of_le hcur' hr
    have hnr : (0 : ℝ) < n := by have : (5 : ℝ) ≤ n := by exact_mod_cast (le_trans hn0 hn)
                                 linarith
    have hq1' : (0 : ℝ) < I.B1.q := by exact_mod_cast hq1
    have hcov' : (1 : ℝ) ≤ cur * ((I.B1.b : ℝ) / I.B1.q) := by exact_mod_cast hcov
    apply certAt_of_fam I hc (p1 := r⁻¹) (p2 := 1 / n) _ (by omega)
    · simp [FamK.E, hk]
    · simp [FamK.rD, hk]; positivity
    · right; positivity
    · right; positivity
    · simp [FamK.rN, FamK.rD, hk]
    · apply box2
      · rw [ha1]; simp only [Int.cast_zero, zero_div]
        refine ⟨by positivity, ?_⟩
        calc r⁻¹ ≤ (cur : ℝ)⁻¹ := inv_anti₀ hcur' hr
          _ ≤ (I.B1.b : ℝ) / I.B1.q := by
            rw [inv_le_iff_one_le_mul₀ hcur']; linarith
      · rw [ha2]; simp only [Int.cast_zero, zero_div]
        exact ⟨by positivity, inv_le_box (by omega) hn hq2 hb2⟩
  | B :: Bs, cur, I, h, n, hn, r, hr => by
    simp only [chainU, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨hk, hc, ha1, ha2, hq1, hq2, hb2, hk1, hraD, hra, hrest⟩ := h
    have hnr : (0 : ℝ) < n := by have : (5 : ℝ) ≤ n := by exact_mod_cast (le_trans hn0 hn)
                                 linarith
    have hraD' : (0 : ℝ) < B.raD := by exact_mod_cast hraD
    have hra' : ((B.raN : ℝ) / B.raD) ≤ cur := by exact_mod_cast hra
    by_cases hle : r ≤ (B.raN : ℝ) / B.raD + (B.B1.b : ℝ) / B.B1.q
    · apply certAt_of_fam B hc (p1 := r - (B.raN : ℝ) / B.raD) (p2 := 1 / n) _ (by omega)
      · simp [FamK.E, hk]
      · simp [FamK.rD, hk]; exact hraD
      · left; exact hk1
      · right; positivity
      · simp [FamK.rN, FamK.rD, hk]; field_simp; ring
      · apply box2
        · rw [ha1]; simp only [Int.cast_zero, zero_div]; constructor <;> linarith
        · rw [ha2]; simp only [Int.cast_zero, zero_div]
          exact ⟨by positivity, inv_le_box (by omega) hn hq2 hb2⟩
    · exact chain_sound n0 hn0 Bs _ I hrest n hn r (by push_cast; linarith [not_le.mp hle])
theorem unif_sound (n0 : ℕ) (hn0 : 5 ≤ n0) (W M : FamK) (Bs : List FamK) (I : FamK) (h : chkAllU n0 W M Bs I = true)
    (n : ℕ) (hn : n0 ≤ n) (r : ℝ) (hr : 1 < r) : CertAt n r := by
  simp only [chkAllU, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hWk, hWc, hWa1, hWa2, hWq1, hWq2, hWb2, hMk, hMc, hMa1, hMa2, hMq1, hMq2, hMb2, hSR, hch⟩ := h
  have hnr : (0 : ℝ) < n := by have : (5 : ℝ) ≤ n := by exact_mod_cast (le_trans hn0 hn)
                               linarith
  have hWq1' : (0 : ℝ) < W.B1.q := by exact_mod_cast hWq1
  have hMq1' : (0 : ℝ) < M.B1.q := by exact_mod_cast hMq1
  have hMq2' : (0 : ℝ) < M.B2.q := by exact_mod_cast hMq2
  have hMb2' : (0 : ℝ) < M.B2.b := by exact_mod_cast hMb2
  have hSR' : (W.B1.q : ℝ) * M.B2.q ≤ W.B1.b * M.B2.b := by exact_mod_cast hSR
  by_cases h1 : r ≤ 1 + ((W.B1.b : ℝ) / W.B1.q) / n
  · apply certAt_of_fam W hWc (p1 := (r - 1) * n) (p2 := 1 / n) _ (by omega)
    · simp [FamK.E, hWk]
    · simp [FamK.rD, hWk]
    · right; have : 0 < r - 1 := by linarith
      positivity
    · right; positivity
    · simp [FamK.rN, FamK.rD, hWk]; field_simp; ring
    · apply box2
      · rw [hWa1]; simp only [Int.cast_zero, zero_div]
        refine ⟨by have : 0 < r - 1 := by linarith
                   positivity, ?_⟩
        have h3 : r - 1 ≤ (W.B1.b : ℝ) / W.B1.q / n := by linarith
        rw [le_div_iff₀ hnr] at h3; linarith
      · rw [hWa2]; simp only [Int.cast_zero, zero_div]
        exact ⟨by positivity, inv_le_box (by omega) hn hWq2 hWb2⟩
  by_cases h2 : r ≤ 1 + (M.B1.b : ℝ) / M.B1.q
  · push_neg at h1
    have hr1 : 0 < r - 1 := by linarith
    apply certAt_of_fam M hMc (p1 := r - 1) (p2 := 1 / (n * (r - 1))) _ (by omega)
    · simp [FamK.E, hMk]; field_simp
    · simp [FamK.rD, hMk]
    · right; exact hr1
    · right; positivity
    · simp [FamK.rN, FamK.rD, hMk]
    · apply box2
      · rw [hMa1]; simp only [Int.cast_zero, zero_div]; constructor <;> linarith
      · rw [hMa2]; simp only [Int.cast_zero, zero_div]
        refine ⟨by positivity, ?_⟩
        have hS : (W.B1.b : ℝ) / W.B1.q < n * (r - 1) := by
          have h3 : (W.B1.b : ℝ) / W.B1.q / n < r - 1 := by linarith
          rw [div_lt_iff₀ hnr] at h3; linarith
        rw [div_le_div_iff₀ (by positivity) hMq2']
        have hR : (1 : ℝ) ≤ ((W.B1.b : ℝ) / W.B1.q) * ((M.B2.b : ℝ) / M.B2.q) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
        have : (1 : ℝ) ≤ (n * (r - 1)) * ((M.B2.b : ℝ) / M.B2.q) := by
          nlinarith [div_pos hMb2' hMq2']
        rw [mul_div_assoc', le_div_iff₀ hMq2'] at this
        linarith
  · push_neg at h2
    exact chain_sound n0 hn0 Bs _ I hch n hn r (by push_cast; linarith)
end PC
end
end
section
open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false
noncomputable section
namespace PC
open Coef
structure PieceK where
  inf : Bool
  bx : Bx
  L : ℤ
  tab : List (List (List (List ℤ)))
  bc : ℤ
  bk : ℕ
  bQ : List ℤ
  dQ : ℤ
namespace PieceK
def raw (pc : PieceK) (i j a b : ℕ) : List ℤ := ((pc.tab.getD i []).getD j []).getD (2 * a + b) []
def Pf (pc : PieceK) (n : ℕ) (i j a b : ℕ) : Ex :=
  if i ≤ n ∧ j ≤ n ∧ a ≤ 1 ∧ b ≤ 1 then ex1 0 (pc.raw i j a b) else .c 0
def rN (pc : PieceK) : Ex := if pc.inf then .c 1 else .v 0
def rD (pc : PieceK) : Ex := if pc.inf then .v 0 else .c 1
def bnd (pc : PieceK) (n : ℕ) : Ex :=
  .add (.add (.mul (.c n) (.add (pc.Pf n 1 0 0 0) (pc.Pf n 0 1 0 0))) (pc.Pf n 0 0 1 0)) (pc.Pf n 0 0 0 1)
def bz (pc : PieceK) (n : ℕ) : Ex := .add (pc.bnd n) (.mul (rpow (.add (.c (-pc.bc)) (.v 0)) pc.bk) (ex1 0 pc.bQ))
def chk (pc : PieceK) (n : ℕ) : Bool :=
  decide (0 < pc.L) && decide (0 < pc.dQ) &&
  (pc.raw 0 0 0 0).all (fun c => decide (c = 0)) &&
  kcheck [pc.bx] (pc.Pf n n n 1 1) &&
  decide (pc.bk = 0 ∨ (if pc.inf then pc.bc ≤ 0 else pc.bc ≤ 1)) &&
  kcheck [pc.bx] (pc.bz n) && kcheck [pc.bx] (.neg (pc.bz n)) &&
  kcheck [pc.bx] (exs (.mul (.c pc.dQ) (ex1 0 pc.bQ)) (.c 1)) &&
  (transient n).all fun s =>
    kcheck [pc.bx] (resGH n s.1 s.2.1 s.2.2.1 s.2.2.2 pc.rN pc.rD (.c pc.L) (pc.Pf n))
end PieceK
end PC
end
end
section
open Finset BdMoran EllGraph
set_option linter.unusedSectionVars false
noncomputable section
namespace PC
open Coef
@[simp] lemma realZero : (Coef.zero : ℝ) = 0 := rfl
section Gen
def homd {R : Type} [Coef R] (U Z : R) : ℕ → List ℤ → R
  | _, [] => Coef.zero
  | d, [c] => Coef.mul (Coef.ofInt c) (rpow Z d)
  | d, c :: c' :: cs => Coef.add (Coef.mul (Coef.ofInt c) (rpow Z d)) (Coef.mul U (homd U Z (d - 1) (c' :: cs)))
def resAbs {R : Type} [Coef R] (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) : R :=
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
lemma ev_homd {R : Type} [Coef R] (xs : List ℝ) (U Z : R) : ∀ (d : ℕ) (c : List ℤ),
    ev xs (homd U Z d c) = homd (R := ℝ) (ev xs U) (ev xs Z) d c
  | _, [] => by simp [homd]
  | d, [c] => by simp only [homd, ev_mul, ev_ofInt, ev_rpow, realMul, realOfInt, rpow_real]
  | d, c :: c' :: cs => by simp only [homd, ev_add, ev_mul, ev_ofInt, ev_rpow, ev_homd xs U Z (d - 1) (c' :: cs),
      realAdd, realMul, realOfInt, rpow_real]
set_option maxHeartbeats 2000000 in
lemma ev_resGH_map {R : Type} [Coef R] (xs : List ℝ) (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) :
    ev xs (resGH n i j a b rN rD cD P) =
      resGH (R := ℝ) n i j a b (ev xs rN) (ev xs rD) (ev xs cD) (fun i j a b => ev xs (P i j a b)) := by
  unfold resGH
  split_ifs <;> simp only [ev_sub, ev_add, ev_mul, ev_neg, ev_ofInt, ev_zero, realAdd, realMul, realOfInt, realZero,
    sub, realNeg] <;> ring
set_option maxHeartbeats 2000000 in
lemma ev_resAbs_map {R : Type} [Coef R] (xs : List ℝ) (n i j a b : ℕ) (rN rD cD : R) (P : ℕ → ℕ → ℕ → ℕ → R) :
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
def slc (pc : PieceF) (i j a b : ℕ) : List ℤ := ((pc.tab.getD i []).drop (((j - i) * 4 + (2 * a + b)) * pc.d)).take pc.d
def rawF (pc : PieceF) (i j a b : ℕ) : List ℤ :=
  if pc.md = 1 then (((pc.m : ℤ) * a - i + pc.m * b - j) * pc.an - (pc.slc i j a b).sum) :: pc.slc i j a b
  else if pc.md = 2 then 0 :: pc.slc i j a b else pc.slc i j a b
def raw (pc : PieceF) (i j a b : ℕ) : List ℤ := if i < j ∨ (i = j ∧ a ≤ b) then pc.rawF i j a b else pc.rawF j i b a
def rawA (pc : PieceF) (i j a b : ℕ) : List ℤ := (pc.raw i j a b).map fun x => (x.natAbs : ℤ)
def BB (pc : PieceF) : ℤ := 2 ^ pc.w
def UZ (pc : PieceF) : ℤ := pc.bx.a + pc.bx.b * pc.BB
def ZZ (pc : PieceF) : ℤ := pc.bx.q * (1 + pc.BB)
def Ut (pc : PieceF) : ℤ := (pc.bx.a.natAbs : ℤ) + (pc.bx.b.natAbs : ℤ)
def Zt (pc : PieceF) : ℤ := (pc.bx.q.natAbs : ℤ) * (1 + 1)
def KZ (pc : PieceF) (n i j a b : ℕ) : ℤ :=
  resGH (R := ℤ) n i j a b (if pc.inf then pc.ZZ else pc.UZ) (if pc.inf then pc.UZ else pc.ZZ)
    (pc.L * rpow pc.ZZ 3) (fun i j a b => homd pc.UZ pc.ZZ 3 (pc.raw i j a b))
def MZ (pc : PieceF) (n i j a b : ℕ) : ℤ :=
  resAbs (R := ℤ) n i j a b (if pc.inf then pc.Zt else pc.Ut) (if pc.inf then pc.Ut else pc.Zt)
    ((pc.L.natAbs : ℤ) * rpow pc.Zt 3) (fun i j a b => homd pc.Ut pc.Zt 3 (pc.rawA i j a b))
def stOK (pc : PieceF) (n i j a b : ℕ) : Bool :=
  decide (0 ≤ pc.KZ n i j a b) && decide (2 * pc.MZ n i j a b < 2 ^ pc.w) &&
    smallDigits pc.w 4 (pc.KZ n i j a b).toNat 5
def Pf (pc : PieceF) (n i j a b : ℕ) : Ex := if i ≤ n ∧ j ≤ n ∧ a ≤ 1 ∧ b ≤ 1 then ex1 0 (pc.raw i j a b) else .c 0
def bnd (pc : PieceF) (n : ℕ) : Ex :=
  .add (.add (.mul (.c n) (.add (pc.Pf n 1 0 0 0) (pc.Pf n 0 1 0 0))) (pc.Pf n 0 0 1 0)) (pc.Pf n 0 0 0 1)
def bz (pc : PieceF) (n : ℕ) : Ex := .add (pc.bnd n) (.mul (rpow (.add (.c (-pc.bc)) (.v 0)) pc.bk) (ex1 0 pc.bQ))
def chk (pc : PieceF) (n : ℕ) : Bool :=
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
namespace PieceF
lemma raw_symm (pc : PieceF) (i j a b : ℕ) : pc.raw i j a b = pc.raw j i b a := by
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
def tree (pc : PieceF) (n i j a b : ℕ) : Ex :=
  resGH (R := Ex) n i j a b (if pc.inf then .c 1 else .v 0) (if pc.inf then .v 0 else .c 1) (.c pc.L)
    (fun i j a b => ex1 0 (pc.raw i j a b))
noncomputable def Pcx (pc : PieceF) (x : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j a b => hor x [] (pc.raw i j a b) / pc.L
lemma ev_tree (pc : PieceF) (n i j a b : ℕ) (x : ℝ) (hL : (pc.L : ℝ) ≠ 0) (hx : pc.inf → x ≠ 0) :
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
structure Good (pc : PieceF) : Prop where
  hL : 0 < pc.L
  hq : 0 < pc.bx.q
  ha : 0 ≤ pc.bx.a
  hab : pc.bx.a < pc.bx.b
  hw : 1 ≤ pc.w
  hlen : ∀ i j a b, (pc.raw i j a b).length ≤ 4
set_option maxHeartbeats 4000000 in
theorem state_halfopen (pc : PieceF) (hg : Good pc) (n i j a b : ℕ) (hst : pc.stOK n i j a b = true) (x : ℝ)
    (hx1 : (pc.bx.a : ℝ) / pc.bx.q ≤ x) (hx2 : x < (pc.bx.b : ℝ) / pc.bx.q) (hxp : pc.inf → 0 < x) :
    0 ≤ ev [x] (pc.tree n i j a b) := by
  obtain ⟨hL, hq, ha, hab, hw, hlen⟩ := hg
  unfold stOK at hst
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨hK0, hM⟩, hsd⟩ := hst
  have hq' : (0 : ℝ) < pc.bx.q := by exact_mod_cast hq
  have hL' : (0 : ℝ) < pc.L := by exact_mod_cast hL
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
theorem state_closed (pc : PieceF) (hg : Good pc) (n i j a b : ℕ) (hst : pc.stOK n i j a b = true) (x : ℝ)
    (hx1 : (pc.bx.a : ℝ) / pc.bx.q ≤ x) (hx2 : x ≤ (pc.bx.b : ℝ) / pc.bx.q) (hxp : pc.inf → 0 < x) :
    0 ≤ ev [x] (pc.tree n i j a b) := by
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · exact pc.state_halfopen hg n i j a b hst x hx1 hlt hxp
  ·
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
  ·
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

end
section
open Finset BdMoran EllGraph
namespace EllBridge
open Bio.ell_graph_suppressors_moran_bd
lemma sdiv {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) : (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
lemma adj_iff {n : ℕ} (u v : LV n) : (G n).adj u v ↔ Adj u v := by
  cases u <;> cases v <;> simp [Adj]
lemma deg_eq {n : ℕ} (v : LV n) : deg v = (G n).deg v := by
  unfold deg FGraph.deg
  congr 1
  ext u
  simp [adj_iff]
lemma fit_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (S : Finset (LV n)) (u : LV n) : 0 < fitness r S u := by
  unfold fitness; split_ifs <;> linarith
lemma sumP {n : ℕ} (r : ℝ) (S : Finset (LV n)) (x : Finset (LV n) → ℝ) :
    ∑ T, P r S T * x T =
      ∑ u, ∑ v, if Adj u v then fitness r S u / (∑ w, fitness r S w) / deg u * x (replace S u v) else 0 := by
  unfold P
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : Adj u v
  · simp only [h, true_and, if_true, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp
  · simp [h]
lemma sum_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (S : Finset (LV n)) :
    ∑ u, ∑ v, (if Adj u v then fitness r S u / (∑ w, fitness r S w) / deg u else 0 : ℝ) = 1 := by
  have hF : 0 < ∑ w, fitness r S w :=
    Finset.sum_pos (fun w _ => fit_pos hr S w) Finset.univ_nonempty
  have hrow : ∀ u : LV n, ∑ v, (if Adj u v then fitness r S u / (∑ w, fitness r S w) / deg u else 0 : ℝ)
      = fitness r S u / (∑ w, fitness r S w) := by
    intro u
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hd : (deg u : ℝ) ≠ 0 := by
      rw [deg_eq]; exact_mod_cast deg_ne_zero hn u
    have : ((univ.filter (Adj u)).card : ℝ) = deg u := rfl
    rw [this]; field_simp
  simp only [hrow]
  rw [← sdiv, div_self hF.ne']
lemma gen_eq {n : ℕ} (r : ℝ) (S : Finset (LV n)) (x : Finset (LV n) → ℝ) :
    ∑ u, ∑ v, (if Adj u v then fitness r S u / deg u * (x (replace S u v) - x S) else 0) = (G n).gen r x S := by
  unfold FGraph.gen
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold FGraph.rate FGraph.flip FGraph.invd
  by_cases hv : v ∈ S
  · simp only [hv, if_true, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · simp [replace, fitness, hu, hv, Finset.insert_eq_of_mem]
    · have e : (G n).adj v u ↔ Adj u v := by
        rw [adj_iff]; constructor <;> intro h <;>
          exact (adj_iff _ _).1 ((G n).symm _ _ ((adj_iff _ _).2 h))
      by_cases ha : Adj u v
      · simp [replace, fitness, hu, ha, e, deg_eq, div_eq_mul_inv]
      · simp [ha, e]
  · simp only [hv, if_false, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · have e : (G n).adj v u ↔ Adj u v := by
        rw [adj_iff]; constructor <;> intro h <;>
          exact (adj_iff _ _).1 ((G n).symm _ _ ((adj_iff _ _).2 h))
      by_cases ha : Adj u v
      · simp [replace, fitness, hu, ha, e, deg_eq, div_eq_mul_inv]
      · simp [ha, e]
    · simp [replace, fitness, hu, hv, Finset.erase_eq_of_notMem]
theorem fix_iff {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (x : Finset (LV n) → ℝ) :
    IsFixationProb r x ↔ (G n).IsFixation r x := by
  unfold IsFixationProb FGraph.IsFixation
  have key : ∀ S : Finset (LV n), x S = ∑ T, P r S T * x T ↔ (G n).gen r x S = 0 := by
    intro S
    have hF : 0 < ∑ w, fitness r S w :=
      Finset.sum_pos (fun w _ => fit_pos hr S w) Finset.univ_nonempty
    rw [sumP, ← gen_eq]
    have h1 := sum_one hn hr S
    have expand : (∑ u, ∑ v, if Adj u v then fitness r S u / (∑ w, fitness r S w) / deg u * x (replace S u v) else 0)
        = x S + (∑ u, ∑ v, (if Adj u v then fitness r S u / deg u * (x (replace S u v) - x S) else 0))
          / (∑ w, fitness r S w) := by
      have hx : (∑ u, ∑ v, (if Adj u v then fitness r S u / (∑ w, fitness r S w) / deg u else 0 : ℝ)) * x S
          = x S := by rw [h1, one_mul]
      have e2 : (∑ u, ∑ v, (if Adj u v then fitness r S u / deg u * (x (replace S u v) - x S) else 0))
          / (∑ w, fitness r S w)
          = (∑ u, ∑ v, if Adj u v then fitness r S u / (∑ w, fitness r S w) / deg u * x (replace S u v) else 0)
            - (∑ u, ∑ v, (if Adj u v then fitness r S u / (∑ w, fitness r S w) / deg u else 0 : ℝ)) * x S := by
        rw [sdiv, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sdiv, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · field_simp
        · simp
      rw [e2, hx]; ring
    rw [expand]
    constructor
    · intro h
      have : (∑ u, ∑ v, (if Adj u v then fitness r S u / deg u * (x (replace S u v) - x S) else 0))
          / (∑ w, fitness r S w) = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h' | h'
      · exact h'
      · exact absurd h' hF.ne'
    · intro h; rw [h, zero_div, add_zero]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, fun S a b => (key S).1 (h2 S a b)⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, fun S a b => (key S).2 (h2 S a b)⟩
end EllBridge
end
noncomputable section
namespace EllData
open PC
set_option maxHeartbeats 0
set_option linter.defProp false
def F0 : FamK := { kind := 1,raN := 0,raD := 1,B1 := ⟨0,3,1,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-393216],[0,0,770862,-1237650,-32719932,590594232,-1806295656,-11330104104],[0,0,15558,-2879088,70049004,-843003498,1986590346,15675112350],[0,0,-5190,627732,-23589318,305284620,-741405594,-5660797410],[0,0,-630,-23610,2179716,-36019656,121054644,747952488]],[[],[0,0,-465797,-5159505,139557876,-622383984,-1993283892,3694398066],[0,0,-182037,13226793,-283232010,2374119180,-3008161350,-39154426164],[0,0,58311,-4768713,140860608,-1578854700,3652140246,29369784780],[0,0,-2628,472410,-18760386,261555888,-824594904,-5373221940]],[[],[0,0,-1062666,-9237774,279790962,-1367081580,-3487256964,9886351158],[0,0,-364074,27302520,-595781538,4854752394,-4516226172,-75627525690],[0,0,116622,-10026162,301741248,-3228896466,6332572074,57045256380],[0,0,-5256,1065948,-42496746,557588406,-1571539488,-10967945256]],[[0,393216],[0,0,-786432,2590362,18269304,-546822168,2006824920,11034223182],[0,0,0,1604004,-38017068,532468830,-1476684786,-10378658988],[0,0,0,-10368,4721190,-111423294,413085534,2370378186],[0,0,0,-1254,-799530,20701014,-95122596,-493162650]],[[0,-393216],[0,0,1688366,-5844480,-77756778,1832651796,-6372281772,-36826468668],[0,0,15558,-7416552,155693298,-2070239874,5871522330,41054966208],[0,0,-5190,200088,-9801774,315255036,-1132675578,-6517438254],[0,0,-630,147234,-4127802,45568278,-189643398,-1102574394]],[[0,-393216],[0,0,1426222,-3955656,-59706294,1330668438,-4726242186,-27099832356],[0,0,15558,-4802226,67048194,-1136586918,4924793790,27206725770],[0,0,-5190,-746934,28909548,-49362228,-1241268366,-2439746766],[0,0,-630,256284,-8320188,62665704,19425522,-751271940]],[[],[0,0,-465797,-5194539,156052716,-957183312,-839436054,10617333966],[0,0,-182037,14455977,-277573098,2232606714,-2551436070,-36457411410],[0,0,58311,-3856995,97690140,-1056740688,2178370254,19009996902],[0,0,-2628,211788,-6841410,80653278,-154584084,-1392143256]],[[],[0,0,-1062666,-9308604,293716662,-1679195082,-2127953040,17155015578],[0,0,-364074,27486912,-514545876,4100770752,-4904215704,-67827232386],[0,0,116622,-7368942,183960822,-1980003972,4161076482,35895430836],[0,0,-5256,392718,-11231556,117063048,-168364824,-1895001282]],[[],[0,0,-465797,-5181249,131805390,-486100464,-2254859688,1475563140],[0,0,-182037,12498069,-205209366,1421194302,-1472337426,-23804992458],[0,0,58311,-3162735,67437150,-744649632,2111728134,15128185248],[0,0,-2628,134718,-3344928,60754416,-300291390,-1549527732]],[[0,786432],[0,0,-1966080,8850840,120000750,-2995446876,9905789220,58721734314],[0,0,0,9464784,-323541144,3947336772,-8006478924,-69047726112],[0,0,0,-2715612,105094110,-1165586310,1910817546,19280234970],[0,0,0,375354,-13774314,155498340,-354813918,-2866236966]],[[0,-393216],[0,0,2343726,-8587296,-251729322,5496713346,-18281863164,-109847604906],[0,0,15558,-18533010,556795854,-7253838900,17770264668,135133786566],[0,0,-5190,3537264,-132304758,1783450770,-4073303382,-32130975096],[0,0,-630,-287136,11228496,-150584352,360472968,2762952390]],[[],[0,0,-465797,-5205453,204286086,-1948863468,2455502808,30730456980],[0,0,-182037,17660739,-383992950,3613420074,-5767042080,-61664471406],[0,0,58311,-4689927,120348546,-1337832738,2778459828,24019338528],[0,0,-2628,293766,-8606892,120306360,-377634882,-2472481620]],[[],[0,0,-1062666,-9322236,386689824,-3573703704,4065714438,55297975176],[0,0,-364074,34097070,-718754088,6739145058,-11150939868,-116361818154],[0,0,116622,-8614650,206103774,-2224023138,4488667902,39773139642],[0,0,-5256,425730,-6978966,78702120,-266129832,-1730901996]]],Dn := [[393216,1179648]],k1 := 1,k2 := 3,Q := [[31140,-1773830,39220266,-366659880,843709440,4578329628,-7388796132],[-31116,2914242,-90517458,1187533356,-5768049480,-4576584024,78308852328],[10380,-1351350,47273682,-669443868,3814349520,-723442044,-58739569560],[1260,54984,-3705192,68158056,-574975872,1139610132,10746443880]],dQ := 2 }
def t0a : F0.chkPre = true := by decide +kernel
def t0b : F0.chkReg 0 0 = true := by decide +kernel
def t0c : F0.chkReg 1 0 = true := by decide +kernel
def t0d : F0.chkReg 1 1 = true := by decide +kernel
theorem t0 : F0.chk = true := F0.chk_of_parts t0a t0b t0c t0d
def F1 : FamK := { kind := 2,raN := 0,raD := 1,B1 := ⟨0,1,20,0⟩,B2 := ⟨0,1,3,0⟩,mode := 0,N := [[[],[0,-98304],[0,0,0,-96],[0,0,-591654,-227832,-288],[0,0,-676818,16799502,-683496],[0,0,63020292,-860077536,61031808],[0,0,0,189060876,-2574141246]],[[],[],[0,-132336,-73560,-2997],[0,-496986,5828436,-3748092,-8991],[0,20646324,-74208900,-124919478,-10582236],[0,0,-48396828,2274700608,-430787430],[0,0,0,-331007400,7478563302]],[[],[],[0,-297440,-147120,-5994],[0,-940566,11712474,-7107090,-17982],[0,41601240,-162394734,-201509592,-19997190],[0,27138816,349246332,2696905830,-717971922],[0,0,81416448,673327836,9526874814]],[[],[0,98304],[],[0,0,723990,301146],[0,0,1173804,-22628232,903438],[0,0,-83666616,272522112,-79709022],[0,0,0,-250999848,807002100]],[[],[0,-98304],[0,229376,0,-96],[0,-724548,-2491986,1535802,-288],[0,3114924,-22461204,128063358,4607406],[0,-3718680,893267772,-4057855584,418119516],[0,0,-11156040,2651769000,-11990978712]],[[],[0,-98304],[0,163840,0,-96],[0,-550368,-2089464,387066,-288],[0,-990114,6884280,80439012,1161198],[0,98089518,-15487752,-1993206984,269854308],[0,0,294268554,-37552230,-6056439408]],[[],[],[0,-132336,-73560,-2997],[0,40734,6609486,-6353898,-8991],[0,16724748,-35421762,-262724304,-18399654],[0,-2774298,-1277253084,6968060298,-851231358],[0,0,-8322894,-3982281984,21224076570]],[[],[],[0,-297440,-147120,-5994],[0,-146046,13728630,-13249260,-17982],[0,37802514,-99504438,-447280074,-38423700],[0,-83262762,-1739605152,11695126410,-1473428772],[0,0,-249788286,-5559038082,35976975930]],[[],[],[0,-132336,-73560,-2997],[0,-167994,6432006,-4792332,-8991],[0,19227708,-53343534,-233749608,-13714956],[0,-56623626,-498584844,4878112944,-762709950],[0,0,-169870878,-1668803904,15109894800]],[[],[0,196608],[0,-98304],[0,220200,2151246,532194],[0,-2750880,8062572,-50881032,1596582],[0,99659658,-663725544,1269363372,-185275350],[0,0,298978974,-1966418712,3741472368]],[[],[0,-98304],[0,393216,0,-96],[0,-1659504,-3082374,384174,-288],[0,9125916,-18582738,151428054,1152522],[0,-121782744,1351343154,-4628220348,497950776],[0,0,-365348232,3971896218,-13762223010]],[[],[],[0,-132336,-73560,-2997],[0,419496,6721854,-6177180,-8991],[0,14184786,-51784878,-232733532,-17869500],[0,8280186,-1098801732,6420359730,-762270354],[0,0,24840558,-3424068270,19738469484]],[[],[],[0,-297440,-147120,-5994],[0,853632,13723350,-13271442,-17982],[0,27329730,-95425776,-457121286,-38490246],[0,55066404,-2498864910,13272141210,-1502904888],[0,0,165199212,-7742562300,40698303678]]],Dn := [[98304],[196608,294912],[0,589824]],k1 := 3,k2 := 4,Q := [[192],[492,6570],[588,7056300,17982],[1323528648,287193384,21164472],[220671600,-1015122924,861574860],[0,662014800,-14957126604]],dQ := 2 }
def t1a : F1.chkPre = true := by decide +kernel
def t1b : F1.chkReg 0 0 = true := by decide +kernel
def t1c : F1.chkReg 1 0 = true := by decide +kernel
def t1d : F1.chkReg 1 1 = true := by decide +kernel
theorem t1 : F1.chk = true := F1.chk_of_parts t1a t1b t1c t1d
def F2 : FamK := { kind := 0,raN := 21,raD := 20,B1 := ⟨0,1,80,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-2621440,7180338,-15540646],[0,0,-10347912,73745135],[0,0,-42551040,185456100]],[[0,-157707,28182,6531283],[0,-2532709,5390585,24461392],[0,-4083580,9707900,22884240]],[[0,-353617,363693,11848749],[0,-5558785,7241383,105045940],[0,-8937900,11963860,151823200]],[[0,2621440,-7022686,14967447],[0,0,12876429,-81234734],[0,0,46627180,-197178680]],[[0,-2353967,5031334,-7940581],[0,4298784,-41855985,217558751],[0,15597680,-92734300,421811220]],[[0,-2434839,5770864,-10550078],[0,3152977,-42345250,282478157],[0,13781740,-96068600,548472940]],[[0,-135443,81400,5081318],[0,-1621568,5268555,-29424029],[0,-2500560,9310100,-70295980]],[[0,-321530,639837,7986253],[0,-4632578,31501648,-198675743],[0,-7359960,55160560,-387629460]],[[0,-144034,156827,4778378],[0,-2008471,11723050,-69146390],[0,-3175620,20796200,-141517000]],[[0,5123745,-12746558,23993893],[0,-1862322,41254652,-151403981],[0,-20324040,117145840,-354598620]],[[0,-2186140,3945194,-3523971],[0,6764973,-49136701,208198479],[0,19526860,-102381420,390192180]],[[0,-116501,22517,4450809],[0,-1165806,5404705,-46107172],[0,-1734520,9752300,-98544640]],[[0,-278201,542960,6338629],[0,-2703576,477515,17736128],[0,-3995920,-926700,11293360]]],Dn := [[2883584],[5242880]],k1 := 0,k2 := 3,Q := [[110,1090034,-13062566],[8384,4198028,-48922784],[14880,4029360,-45768480]],dQ := 2 }
def t2a : F2.chkPre = true := by decide +kernel
def t2b : F2.chkReg 0 0 = true := by decide +kernel
def t2c : F2.chkReg 1 0 = true := by decide +kernel
def t2d : F2.chkReg 1 1 = true := by decide +kernel
theorem t2 : F2.chk = true := F2.chk_of_parts t2a t2b t2c t2d
def F3 : FamK := { kind := 0,raN := 17,raD := 16,B1 := ⟨0,3,160,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-524288,1405395,-2872260],[0,0,-1506880,5179167],[0,0,-7120640,18285168]],[[0,-39312,50130,1391400],[0,-343200,-1741786,19565005],[0,-485888,-3254944,30384720]],[[0,-87732,150993,2805579],[0,-747772,-4536200,49289179],[0,-1052096,-8541568,78758192]],[[0,524288,-1366092,2705976],[0,0,1849299,-5079071],[0,0,7605168,-17581680]],[[0,-459486,881136,-630045],[0,785721,-6629746,23392455],[0,2849040,-14571040,43577840]],[[0,-479295,1043730,-1110483],[0,589297,-3686572,-12590034],[0,2562448,-9852608,-18872608]],[[0,-32427,66825,749619],[0,-143391,-1874736,8587412],[0,-152432,-3544064,12897344]],[[0,-77841,263052,874710],[0,-584964,-1250767,22764935],[0,-793920,-3054960,37706480]],[[0,-35226,109224,503874],[0,-274745,-2405096,34249668],[0,-377104,-4620928,59295808]],[[0,1019457,-2442123,4410576],[0,-329128,7311189,-22649554],[0,-3807104,20715984,-54205472]],[[0,-419967,654471,158040],[0,1212935,-6443413,4057630],[0,3483632,-13523408,6714080]],[[0,-27432,53046,603063],[0,-23361,-3337306,23088353],[0,45168,-6100640,39139984]],[[0,-65412,199278,823761],[0,-126530,-7264165,51531581],[0,-18208,-13543888,89008208]]],Dn := [[589824],[1048576]],k1 := 0,k2 := 3,Q := [[18,232308,-2782800],[1562,3283380,-39130010],[2720,5102912,-60769440]],dQ := 2 }
def t3a : F3.chkPre = true := by decide +kernel
def t3b : F3.chkReg 0 0 = true := by decide +kernel
def t3c : F3.chkReg 1 0 = true := by decide +kernel
def t3d : F3.chkReg 1 1 = true := by decide +kernel
theorem t3 : F3.chk = true := F3.chk_of_parts t3a t3b t3c t3d
def F4 : FamK := { kind := 0,raN := 173,raD := 160,B1 := ⟨0,9,320,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-5242880,13640031,-25961322],[0,0,-11567775,21204656],[0,0,-60274400,113323520]],[[0,-493737,1847910,1359009],[0,-2703860,-63113060,817780587],[0,-3190400,-114051200,1402911840]],[[0,-1099446,4399179,1829682],[0,-6204860,-133790311,1766678289],[0,-7420800,-243197920,3034030880]],[[0,5242880,-13146573,23997069],[0,0,14263436,-26353527],[0,0,63451520,-116367840]],[[0,-4454049,8253843,-7133007],[0,7503839,-83944507,399122030],[0,26093280,-168851040,707774400]],[[0,-4690176,9968949,-11985282],[0,5216581,-71308953,446151066],[0,22857120,-152188960,803046720]],[[0,-365211,811983,3121917],[0,-445110,-50370839,578352782],[0,315200,-89062880,985775040]],[[0,-919863,3677964,-2489610],[0,-2849406,-90429055,1116046043],[0,-2179520,-166463200,1927448160]],[[0,-427242,1814151,-2123283],[0,-1199389,-46068905,543322076],[0,-798880,-84628000,941032320]],[[0,10119423,-22828710,37620546],[0,-2547668,53712431,-95149246],[0,-34335360,159978720,-275049920]],[[0,-3974541,5775579,-566742],[0,10333879,-77110590,411115493],[0,29542880,-149758400,708972960]],[[0,-303552,777573,1575978],[0,2164158,-90991989,752367806],[0,4621760,-158846880,1289731520]],[[0,-743256,2829711,-3196131],[0,4931820,-242352185,2002034899],[0,10684800,-425325600,3453821280]]],Dn := [[6094848],[10485760]],k1 := 0,k2 := 3,Q := [[558,232686,-2718018],[16398,136523862,-1635561174],[26560,234191040,-2805823680]],dQ := 2 }
def t4a : F4.chkPre = true := by decide +kernel
def t4b : F4.chkReg 0 0 = true := by decide +kernel
def t4c : F4.chkReg 1 0 = true := by decide +kernel
def t4d : F4.chkReg 1 1 = true := by decide +kernel
theorem t4 : F4.chk = true := F4.chk_of_parts t4a t4b t4c t4d
def F5 : FamK := { kind := 0,raN := 71,raD := 64,B1 := ⟨0,27,640,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-2097152,5284383,-9934002],[0,0,-3817825,11110875],[0,0,-20495808,44985152]],[[0,-236340,633009,3020316],[0,-952092,-22670603,271758887],[0,-925952,-38907712,437829696]],[[0,-529269,1639092,5167032],[0,-2099111,-48654332,584553536],[0,-2019392,-84257024,945352704]],[[0,2097152,-5048160,9047883],[0,0,4767268,-11123306],[0,0,21417728,-42619264]],[[0,-1693107,2560350,140088],[0,2321442,-21853052,77814421],[0,8369024,-42756352,127318208]],[[0,-1813305,3457506,-3102723],[0,1896980,-26602544,144206046],[0,7996160,-52966400,245001344]],[[0,-163917,305058,892242],[0,135282,-25164512,280050162],[0,663424,-42117120,457166720]],[[0,-432159,1605123,-1354431],[0,-815069,-37640160,493680830],[0,-173760,-66091008,813790336]],[[0,-197223,676884,-259896],[0,-911690,-9012875,208739669],[0,-964992,-16613184,343247040]],[[0,4006236,-8379189,13033254],[0,453832,-11960793,147825787],[0,-10043904,2936896,207487808]],[[0,-1464333,1616121,1389492],[0,1471291,20338986,-142804449],[0,6357824,29024640,-238087616]],[[0,-128895,248118,927498],[0,1519105,-48625972,386828671],[0,2840000,-80464640,632298048]],[[0,-328302,1082874,-141765],[0,2795202,-100991759,815356537],[0,5471104,-168646208,1338402752]]],Dn := [[2555904],[4194304]],k1 := 0,k2 := 3,Q := [[234,506220,-6040632],[5298,45366068,-543517774],[8064,73083648,-875659392]],dQ := 2 }
def t5a : F5.chkPre = true := by decide +kernel
def t5b : F5.chkReg 0 0 = true := by decide +kernel
def t5c : F5.chkReg 1 0 = true := by decide +kernel
def t5d : F5.chkReg 1 1 = true := by decide +kernel
theorem t5 : F5.chk = true := F5.chk_of_parts t5a t5b t5c t5d
def F6 : FamK := { kind := 0,raN := 737,raD := 640,B1 := ⟨0,61,964,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-20971520,50115894,-87870657],[0,0,-70616035,593488691],[0,0,-226428800,1117851520]],[[0,-3104982,13235163,-43785],[0,-7227825,-198202129,2198698323],[0,-3779200,-335370880,3374604160]],[[0,-6898014,29929758,-867360],[0,-17416089,-374072878,4377075809],[0,-10481280,-644616960,6719857280]],[[0,20971520,-47013414,74609223],[0,0,15501856,168615161],[0,0,134533120,83041920]],[[0,-15873939,18646989,22739010],[0,17277072,-170923543,836468693],[0,63907840,-306252160,1230226560]],[[0,-17454786,30441834,-25239342],[0,13482655,-222932604,1835467358],[0,61808000,-413857280,2876476160]],[[0,-1947807,8147763,-36937026],[0,9308724,-438055617,3911161407],[0,18874880,-691507840,6089747840]],[[0,-5316333,27769698,-86845254],[0,7998556,-692137593,5847659086],[0,24798720,-1127685760,9179390720]],[[0,-2239707,6522297,9959211],[0,-6836407,-81106762,913819623],[0,-5216640,-139843840,1379045760]],[[0,39510750,-73842360,100339791],[0,-3437471,80975788,248601425],[0,-98344320,298216960,145193600]],[[0,-13193046,10559691,22389564],[0,24912780,-198547863,1270111105],[0,69312000,-329599360,1896592000]],[[0,-1417383,6087366,-24462888],[0,10442226,-355129875,2876580310],[0,19365120,-559382400,4472518400]],[[0,-3786777,19650708,-71879124],[0,22307721,-849009246,6777518201],[0,43157120,-1349323520,10571259520]]],Dn := [[27328512],[41943040]],k1 := 0,k2 := 3,Q := [[5004,52542,87570],[124684008,-1127803446,-4397396646],[191349760,-1731045120,-6749208320]],dQ := 2 }
def t6a : F6.chkPre = true := by decide +kernel
def t6b : F6.chkReg 0 0 = true := by decide +kernel
def t6c : F6.chkReg 1 0 = true := by decide +kernel
def t6d : F6.chkReg 1 1 = true := by decide +kernel
theorem t6 : F6.chk = true := F6.chk_of_parts t6a t6b t6c t6d
def F7 : FamK := { kind := 0,raN := 187377,raD := 154240,B1 := ⟨0,28,295,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-1263534080,2802512426,-4100788601],[0,0,-541518213,-2839314874],[0,0,-6241938560,4053118720]],[[0,-216213977,402658564,3282020119],[0,-543596699,3571315954,-30114003039],[0,-337322880,4207975680,-48549662080]],[[0,-498030869,1372809907,4812497536],[0,-935187971,5689136757,-78088993865],[0,-333621120,5272077440,-118657603200]],[[0,1263534080,-2675827133,4491429152],[0,0,1896836018,-8060763775],[0,0,7889992960,-20065852800]],[[0,-879850860,638608544,2746612127],[0,785544816,-1733845716,-34523083851],[0,2820741120,-3675230720,-53669813120]],[[0,-1005433583,1090993015,5558275884],[0,763232943,9089283715,-193052617055],[0,3035288960,10580092800,-280941219200]],[[0,-38148922,-1464874502,7982717057],[0,-965633458,8980546869,40075854098],[0,-1276181760,15429706880,40440802560]],[[0,-183026620,-1582298207,7355906012],[0,-2864057478,10859122965,243591662186],[0,-3648392960,18287465600,326368446720]],[[0,-66043943,-1107311051,4321082087],[0,-1653849394,6619467782,152970872386],[0,-2184346880,11427024640,205536830720]],[[0,2338109942,-3836612829,5114270945],[0,-102168704,6724024111,-20186887946],[0,-4718510080,16914421120,-38248126720]],[[0,-693516530,199785684,2883992349],[0,1076972119,-1502931782,-38021312858],[0,2863774080,-2493443840,-58832380160]],[[0,-24477054,-795504255,3358538477],[0,-625770085,3927116127,64739636046],[0,-827497600,7050464640,83992625920]],[[0,-122826298,-1095954580,5508329463],[0,-1491820164,9491341573,119061938450],[0,-1846561280,15422303360,155777772800]]],Dn := [[1806450688],[2527068160]],k1 := 0,k2 := 3,Q := [[179057368,-1586598230,-6564040238],[-1623442212,14657525390,60228006078],[-2621463040,23609516800,97099324160]],dQ := 2 }
def t7a : F7.chkPre = true := by decide +kernel
def t7b : F7.chkReg 0 0 = true := by decide +kernel
def t7c : F7.chkReg 1 0 = true := by decide +kernel
def t7d : F7.chkReg 1 1 = true := by decide +kernel
theorem t7 : F7.chk = true := F7.chk_of_parts t7a t7b t7c t7d
def F8 : FamK := { kind := 0,raN := 11918987,raD := 9100160,B1 := ⟨0,42,295,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-74548510720,157967259359,-245193011518],[0,0,-27254532084,31771760681],[0,0,-274570027520,413174564480]],[[0,-16034741632,58140676230,-224545334104],[0,-19455609531,-67729991645,1294966766535],[0,427707520,-172311529600,1941655638400]],[[0,-36203440091,156957719100,-678153142303],[0,-31319782061,-366107728209,3943026102540],[0,16534990720,-691493857920,5903637798400]],[[0,74548510720,-143509463825,224176888754],[0,0,55550787223,-182355741092],[0,0,287464954240,-567085570560]],[[0,-44685052048,-23573133493,330473372229],[0,15771835263,145052705105,-1982594360304],[0,87625440640,215082281600,-2952383109120]],[[0,-55458394082,78272530154,-70623604688],[0,42355294934,-746525283955,3112186632192],[0,136884606720,-1041285808000,3951071068160]],[[0,-2608593078,-79333652762,291690814688],[0,68256941260,-2121945794808,17092650480200],[0,88271552000,-2499486346240,20663551308800]],[[0,-9955393357,-167878439274,515587684976],[0,106713531890,-4515941874741,41995211618056],[0,146967584000,-5320890852480,51075266810880]],[[0,-88426884,-207117869049,1010660332864],[0,-61027956089,641533608270,2862153689065],[0,-75231022720,1108126483200,1993253545600]],[[0,134850998100,-178393869563,158542034105],[0,4439080721,235984316907,-690999063794],[0,-200176219520,563491007360,-1095131454720]],[[0,-33970661270,49216929853,-641581256862],[0,66201710439,-711135146331,2919470245503],[0,133563048320,-953269060480,4583832493440]],[[0,5489835715,-275545539451,2032617200159],[0,-10625739134,599533378086,-4616869162712],[0,-21494577920,1160616206080,-8801456348160]],[[0,16285284470,-795665102232,5702509739927],[0,-159454172176,2302319855207,-3058515605443],[0,-221752698880,4056678424960,-12473853216640]]],Dn := [[120732172288],[149097021440]],k1 := 0,k2 := 3,Q := [[3153892196,-74249106932,449090668208],[-17681291216,436627944112,-2589933533070],[-26645268480,652445071360,-3883311276800]],dQ := 2 }
def t8a : F8.chkPre = true := by decide +kernel
def t8b : F8.chkReg 0 0 = true := by decide +kernel
def t8c : F8.chkReg 1 0 = true := by decide +kernel
def t8d : F8.chkReg 1 1 = true := by decide +kernel
theorem t8 : F8.chk = true := F8.chk_of_parts t8a t8b t8c t8d
def F9 : FamK := { kind := 0,raN := 13214603,raD := 9100160,B1 := ⟨0,63,295,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-298194042880,562778097896,-549027499895],[0,0,86434443754,-1288950738753],[0,0,-530011518720,-748133253760]],[[0,-84097860238,426502480152,-1866849461057],[0,-47620223906,-699080607946,6770693079597],[0,42752551680,-1204697381120,9170404135040]],[[0,-183393293818,884639133777,-3422737856167],[0,-77835050379,-1329749903829,9492033776468],[0,120549819520,-2372439012480,13744845263360]],[[0,298194042880,-518987598654,759982641376],[0,0,106923972070,-335282335894],[0,0,684787040000,-1190464730880]],[[0,-165509718346,-13404017081,816154743985],[0,73332926778,-216931759996,-4983366099071],[0,259591164160,-213052945920,-6134208552320]],[[0,-209612140416,37205461762,2763194365407],[0,86711675848,1824409715713,-36188496434716],[0,322291266560,1875097068160,-41056027051520]],[[0,-12563558350,141283712038,-4347701679986],[0,-32586434474,-2768489800898,39808200271603],[0,-20366158080,-3063532463360,46605568524160]],[[0,-73241212919,1341432786337,-18910971286725],[0,-211085126612,-9793371476861,146253725424068],[0,-140906877440,-11765478561920,174467503106560]],[[0,-43599879736,468022874368,-5776438200071],[0,6628359030,-7403481134333,83378589168389],[0,55055968000,-8291983890560,93942617009280]],[[0,525633287795,-555283285501,406106193010],[0,93976539913,-1015067773809,12019491647263],[0,-481116359040,-453579274880,12175841176960]],[[0,-115515420636,-167554545774,2284496798703],[0,35218603921,2426237298510,-38276887112442],[0,164412590720,2733051052800,-42721374531840]],[[0,62592514152,-1355148726246,5011594761292],[0,-248791293583,2930344989398,18797311263996],[0,-330344908160,4572520994560,14214195115520]],[[0,34519459632,-602756207018,-5723333338604],[0,-308471674638,-450716844025,89066156702138],[0,-362058965760,191512867200,99857566306560]]],Dn := [[567838179328],[596388085760]],k1 := 0,k2 := 3,Q := [[80614721992,-1274915243266,3733698922114],[-291476383836,4646627365186,-13541386159194],[-395056145920,6286590731520,-18340808270080]],dQ := 2 }
def t9a : F9.chkPre = true := by decide +kernel
def t9b : F9.chkReg 0 0 = true := by decide +kernel
def t9c : F9.chkReg 1 0 = true := by decide +kernel
def t9d : F9.chkReg 1 1 = true := by decide +kernel
theorem t9 : F9.chk = true := F9.chk_of_parts t9a t9b t9c t9d
def F10 : FamK := { kind := 0,raN := 15158027,raD := 9100160,B1 := ⟨0,189,590,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-74548510720,139048969276,-209984310865],[0,0,2968758425,32954772136],[0,0,-99783254400,182804014080]],[[0,-22297904594,40384454229,-201550993],[0,-14121585336,75898615003,-809379860],[0,4295275520,35390522240,-546009600]],[[0,-45327757531,-2206452976,721679850304],[0,-38513705535,512804755160,-3021407421969],[0,318505600,441539763200,-3123056609920]],[[0,74548510720,-116761672629,169408913590],[0,0,11090687016,-109590019157],[0,0,95442478080,-218685944960]],[[0,-35345679404,-15858880765,-78604887270],[0,3114515824,14516928297,127796470988],[0,28683704320,24124524160,167479344640]],[[0,-44903439651,-56678260821,614730528650],[0,-12690626335,485010618955,-4091611050475],[0,22158889600,457783548800,-3962437168000]],[[0,16368062221,-490734236167,2585337018999],[0,9077027684,-564974774338,5218247248041],[0,-4258874880,-123525571840,2573916554880]],[[0,20674888703,-1071487510576,6624715941235],[0,-55235855573,467471262613,228457249559],[0,-62600000640,1189563815040,-4679329572480]],[[0,62523239618,-1895290066649,12331568660348],[0,49615931127,-1135652016115,3676262932222],[0,-3448960640,420563894400,-5921419511040]],[[0,127815153403,-102950125635,55787193273],[0,15226491593,56269264810,-67132404040],[0,-81000524160,124035180800,-98645734400]],[[0,-22287296647,-9324385413,-198983869826],[0,4037712141,101177949884,-1032055489733],[0,19865649280,93658846720,-738923891840]],[[0,19709565526,-548547547317,3488285467639],[0,17533966153,-710530134900,6849200604710],[0,536909440,-205845619200,3308545171200]],[[0,18213844999,-817702986548,5604220831888],[0,167859622117,-5511830635689,46727425150791],[0,130596396160,-4126622254720,35961402577280]]],Dn := [[173800603648],[149097021440]],k1 := 0,k2 := 3,Q := [[21215894,381886092,403101986],[124279790,1473264036,1618759720],[91001600,982817280,1092019200]],dQ := 2 }
def t10a : F10.chkPre = true := by decide +kernel
def t10b : F10.chkReg 0 0 = true := by decide +kernel
def t10c : F10.chkReg 1 0 = true := by decide +kernel
def t10d : F10.chkReg 1 1 = true := by decide +kernel
theorem t10 : F10.chk = true := F10.chk_of_parts t10a t10b t10c t10d
def F11 : FamK := { kind := 0,raN := 18073163,raD := 9100160,B1 := ⟨0,228,949,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-74548510720,131647213005,-205780754011],[0,0,-10250156047,173933128746],[0,0,-66513069440,210231896320]],[[0,-23476072088,44517989236,-175800079],[0,-3491872230,-27582991445,-875594728],[0,8281145600,-38721180800,-509608960]],[[0,-47952852318,80259497605,-190039885399],[0,-38219323880,963558489097,-9300064347143],[0,-4004070400,612067661440,-6172283621760]],[[0,74548510720,-108184664000,161086964696],[0,0,13665312702,-147252778195],[0,0,58186423040,-172038524800]],[[0,-28831212956,-56715810102,-142398063990],[0,-8353182309,98200697932,2164247607741],[0,7434830720,91766013440,1520882440320]],[[0,-24328026317,-495918499776,3340147408668],[0,-77955307822,1129435943831,-3256543261798],[0,-41442128640,984610011520,-3704001724160]],[[0,44545035402,-218127328790,-4573547239849],[0,-105011487466,2550190477305,-4048036710062],[0,-90837797120,1814890409600,-652972880640]],[[0,143939695452,50157114847,-25190961289396],[0,-358054409080,3842650528137,5316573526180],[0,-306129382400,2563141965440,14985233472000]],[[0,-5977202686,495756222780,-5954916645216],[0,303573775198,13197336384686,-200009864996344],[0,206992239360,8656454398720,-131897063828480]],[[0,127914842097,-159396579321,700008868412],[0,-5675704715,273357108198,-1356191815803],[0,-61744585600,256133103360,-1229622719360]],[[0,-14726637387,-323269299115,2854208944146],[0,-15427492104,998199359983,124751409022],[0,-3712865280,818113484160,-1208555848960]],[[0,20054732089,1239674541693,-18001103181537],[0,113485212982,-3597996732056,43698011274965],[0,67286583040,-2982595640320,37557588841600]],[[0,60150673184,2588250470785,-41171945763144],[0,-69262306865,-9310352535625,99492941767515],[0,-73847798400,-7437333264000,85596696470400]]],Dn := [[221562191872],[149097021440]],k1 := 0,k2 := 3,Q := [[27046166,351600158,351600158],[153431150,1805281788,1751189456],[91001600,1055618560,1019217920]],dQ := 2 }
def t11a : F11.chkPre = true := by decide +kernel
def t11b : F11.chkReg 0 0 = true := by decide +kernel
def t11c : F11.chkReg 1 0 = true := by decide +kernel
def t11d : F11.chkReg 1 1 = true := by decide +kernel
theorem t11 : F11.chk = true := F11.chk_of_parts t11a t11b t11c t11d
def F12 : FamK := { kind := 0,raN := 19226268167,raD := 8636051840,B1 := ⟨0,342,949,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-282986146693120,477958246438820,-619303291182627],[0,0,14084235902531,-61748227440706],[0,0,-152227685783680,172047424756480]],[[0,-102583614901607,249832323575226,-506880236398],[0,-30547407478601,-35323884882299,-1680092291531],[0,16728032414080,-104297598071680,-803152821120]],[[0,-225159182656441,854570262082534,-3100198791748144],[0,-50462479526612,-651676413582266,5608040819622671],[0,46323782069760,-664267835429120,4288948333454720]],[[0,282986146693120,-375419356263954,368829913190780],[0,0,16288180998080,94926681266492],[0,0,135413292851200,-68777516853760]],[[0,-113272824592706,199293382357896,-2655366659582158],[0,10296047641404,-368266086949042,-1384870465919365],[0,43974775969280,-280205338000640,88821793174400]],[[0,-164601902649127,478703658551170,-4067207016857552],[0,4117143906544,-1244514835749113,7128973121300629],[0,57619737876480,-881559535775360,5494489354007680]],[[0,76017127217453,-1297389781545175,4796607677034274],[0,-167095298369854,1497326115099456,6615589439426905],[0,-122303766158080,1302731147960320,2222703842320000]],[[0,198741777394757,-2725808104199233,-26208689870226],[0,-701993550479030,5514349486991087,23324133214053437],[0,-473342001350400,4109042101523840,13520006873127040]],[[0,74541211235000,-1561534017677521,5622226132673134],[0,-334057902618088,3117558514425504,5319281190938954],[0,-218526655759360,2329937698017280,1194728683649280]],[[0,504584367091962,-775049697937036,3622300343480331],[0,49813250429185,-1447987284271637,10829980550092491],[0,-140465383177600,-578710469850240,5058075110325120]],[[0,933539221264893,-4751868042051027,-88118699054306039],[0,-2264443380480042,8126238365916388,250679487135735273],[0,-1625011330525440,6301934292892160,174783317343340160]],[[0,-77686850349117,-15421920641862632,246226124133372429],[0,185896389783296,46688544209363809,-646410213045003749],[0,133755170897920,32220824425329280,-457077785372490880]],[[0,-1319707420188934,47301541872182715,-393629207655459114],[0,2856701644331326,-72692294409234109,604527571239051232],[0,2097679719832320,-57981994343012480,482279416855408640]]],Dn := [[977026563899392],[565972293386240]],k1 := 0,k2 := 3,Q := [[89449453482,1282108833242,1013760472796],[349981155980,4290862113026,3360184583062],[172721036800,2055380337920,1606305642240]],dQ := 2 }
def t12a : F12.chkPre = true := by decide +kernel
def t12b : F12.chkReg 0 0 = true := by decide +kernel
def t12c : F12.chkReg 1 0 = true := by decide +kernel
def t12d : F12.chkReg 1 1 = true := by decide +kernel
theorem t12 : F12.chk = true := F12.chk_of_parts t12a t12b t12c t12d
def F13 : FamK := { kind := 0,raN := 22338522887,raD := 8636051840,B1 := ⟨0,513,949,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-1131944586772480,1846019709299480,-1439873748657234],[0,0,218855828552884,-2439035167748832],[0,0,-319084843384320,-838180647383040]],[[0,-459234344707028,1520046939663417,-9887504296350527],[0,-69898323367582,-1759702489465718,27257765727648975],[0,71972856034560,-1192414221756160,15333698664252800]],[[0,-961321431201582,2548242435109536,-12267327166806481],[0,-130941747457507,-3471943288512958,53560037542708383],[0,158031112620160,-2249121524898560,28485231113522560]],[[0,1131944586772480,-1455623663006392,1565242346056653],[0,0,-55263129536092,792466994643010],[0,0,307823431784960,20294721824000]],[[0,-417877304167763,705286210294446,-12073048189005254],[0,8181682299529,-2541623556921779,21788381035200706],[0,99893211633280,-1380015175876480,13214523811390720]],[[0,-633492550377918,-222048563627374,12975118226179340],[0,-65667144928059,847411473690830,-33755368818289808],[0,114021792443520,457106223891200,-19156697456732160]],[[0,595379199292713,-19305448503231935,146538248293390118],[0,-754366055769305,21919343378677621,-128503376986518399],[0,-498257010908800,14938322938913920,-95238181062327680]],[[0,2631857541036416,-87355043826417246,662687323247694129],[0,-4251588374010254,118650581395255817,-870290593545805857],[0,-2641958250996480,76923999551002240,-569270496580506240]],[[0,-8595777053259,-7295904545538389,47097668073569487],[0,-400750534971350,11521847792489487,-28572781769598087],[0,-190079500998400,7197294239507840,-24509814642119040]],[[0,1834774919192072,-808813965369861,1750835444319786],[0,138862074761344,234221374105549,-752851156897093],[0,-354838098001920,298004240842880,-762900183493760]],[[0,-238050764934070,508214055463334,-4088165982927554],[0,8457134569200,171147577178274,-30621855627860633],[0,58725152512000,-34699656293120,-13736149978578560]],[[0,286976414199475,4926281276365757,-93795731626895749],[0,60797849466514,-35645733513122885,938864909952757029],[0,-36772308734720,-18214081034448000,471478574536727680]],[[0,855000499096282,87688477081797647,-1196612717435095290],[0,-1329736415629936,-111667345372002714,1511961707955076269],[0,-833620812011520,-73653967157838080,999406296031178880]]],Dn := [[4723965156917248],[2263889173544960]],k1 := 0,k2 := 3,Q := [[137676596827880,-3290831074125672,19775008592701054],[-187388751298420,6812541325143080,-54515531455297950],[-121422888870400,4020600294630400,-30667397328505600]],dQ := 2 }
def t13a : F13.chkPre = true := by decide +kernel
def t13b : F13.chkReg 0 0 = true := by decide +kernel
def t13c : F13.chkReg 1 0 = true := by decide +kernel
def t13d : F13.chkReg 1 1 = true := by decide +kernel
theorem t13 : F13.chk = true := F13.chk_of_parts t13a t13b t13c t13d
def F14 : FamK := { kind := 0,raN := 27006904967,raD := 8636051840,B1 := ⟨0,523,645,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-282986146693120,453051536810496,-589525144278201],[0,0,32749254848741,-16333514097730],[0,0,-53172171178880,79192595372800]],[[0,-118458637504387,251279335445525,-249577669517],[0,-15252950709835,146782219177,-389951997851],[0,11356408169600,-36349142194560,-112268673920]],[[0,-247921381346569,582605036168866,-911071938132285],[0,-27229745355607,-155219186218385,1514932619687338],[0,25554077394560,-143488001321600,708622597679360]],[[0,282986146693120,-334615588185156,337792031251736],[0,0,-17573006827887,15469477744625],[0,0,41789854853760,-43050718422400]],[[0,-93024404092700,-186389141371105,-276577435582930],[0,-1510627247782,15136441238718,246336086661759],[0,12902261448960,32765180680960,133832895364480]],[[0,-153376822357720,202225978945911,-3643879352706294],[0,-10846508834935,-279718737447967,4677928993808749],[0,18092528604800,-135767370976640,2308477109194880]],[[0,18604880818540,961532005132813,-15054139314321641],[0,21398245187457,-275336614215142,-196478282101737],[0,5449348711040,-244106641309440,2106238047205760]],[[0,-21304857425133,-240683628930576,-2167082904416111],[0,-46975302485271,-2005304741137935,29205782065150528],[0,-14793556801920,-728407792444800,11430540038594560]],[[0,657977492363,-874678976140897,20331164180830995],[0,-60510372584506,1491507018564477,-27591147295078227],[0,-23127346827520,694433564506240,-13447550398189440]],[[0,484929411871531,-143257582302758,-4516970107313901],[0,11847899791509,-172578268999301,5935437526656046],[0,-65746262657920,-44933377723520,2913613897675520]],[[0,963052160028962,-19439128212219143,86526694844582999],[0,-875967915729268,16071386742385143,-68814727664802382],[0,-472944742965760,8933555189836160,-38728771734864640]],[[0,-674563062946357,40146542074286539,-369213043044280608],[0,1122748077681607,-24929189342641200,141499225682930450],[0,525080587923840,-15305156512921600,107349837873491200]],[[0,-246197026538997,-50697029653294868,785136362048991526],[0,716714272163953,26806324650676583,-359785969140491807],[0,308471135672960,17548189621272960,-250694575731117440]]],Dn := [[1486938377224192],[565972293386240]],k1 := 0,k2 := 3,Q := [[45377758094,907555161880,499155339034],[153405377962,1434508267856,779903995702],[51816311040,414530488320,224537347840]],dQ := 2 }
def t14a : F14.chkPre = true := by decide +kernel
def t14b : F14.chkReg 0 0 = true := by decide +kernel
def t14c : F14.chkReg 1 0 = true := by decide +kernel
def t14d : F14.chkReg 1 1 = true := by decide +kernel
theorem t14 : F14.chk = true := F14.chk_of_parts t14a t14b t14c t14d
def F15 : FamK := { kind := 0,raN := 4387221763207,raD := 1114050687360,B1 := ⟨0,523,860,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-146020851693649920,236556761066407047,-370487239268007656],[0,0,11520466851595148,-30991268050378419],[0,0,-16661742080156160,22328917926756480]],[[0,-63638713510441105,109880674883390576,-114905892585810],[0,-6287795395775743,-73071760097285714,1380342556701973311],[0,3554935743365760,-30549497948785920,401496069369732480]],[[0,-132831211829196360,45433789928429274,2658788297560959955],[0,-8997217943344874,-45885061499837290,1057857306219398068],[0,8620524218791680,-17189802105964800,82756141259850240]],[[0,146020851693649920,-172937198538063577,260384412992284514],[0,0,-5265053084192894,-11409235108970784],[0,0,13099007981978880,-25346881238814720]],[[0,-41810424115556732,-273135136872889897,1185070432594492854],[0,-7522609439174563,267977727863287102,1425023222273085759],[0,1349115382392960,101051081647676160,314225794724699520]],[[0,-77661062602329452,-59310591556375595,251601772602309103],[0,-5214720777936888,44361464710741722,1713956587602547773],[0,5053333917864960,17920619356872960,477235919400589440]],[[0,6917334733665762,-140755888221197723,491992560284662677],[0,4156885536307280,-276083667297394224,-557893963466913126],[0,623868384921600,-68393799798405120,-203891328699252480]],[[0,-60275801054096399,326788528317624113,-2727176454631614540],[0,22497567113492357,-1511813462307196835,8196256116805060381],[0,11642943733599360,-467372114614704000,2614680305385982080]],[[0,-33567841420734628,-118513937613004434,1476310907942486880],[0,-107615050395473,7703336407118677,-2394684557306028767],[0,2808521782834560,12266812118520960,-821412966854962560]],[[0,229658577314838920,334039090139788724,-348425307891532136],[0,7863246906843651,-521291736725725789,583274005491330554],[0,-17141897926408320,-179882422335957120,199127647960101120]],[[0,77385288460123508,-6068325734920568126,34967433494393989070],[0,-138846404477992489,8125082035396138681,-45860869802588140741],[0,-46931613306414720,2876638184011812480,-16297317161459018880]],[[0,-38554757158958782,9137998353386287006,-66841929757270052262],[0,175017776091276034,-15703946127352968948,113903929461744948670],[0,54167372520817920,-5340718889379095040,38784883704450374400]],[[0,-105690440000428038,19508316442398351938,-146452941526584280435],[0,157865417423336694,-27915547141842080492,209190163422106011633],[0,54858083946981120,-9769908137751989760,73234883665263565440]]],Dn := [[1004063010200485888],[292041703387299840]],k1 := 0,k2 := 3,Q := [[38301964195270,444302784665132,229811785171620],[64763256746978,230944526513269834,-2760685113403946622],[15596709623040,67134922521688320,-802992138739464960]],dQ := 2 }
def t15a : F15.chkPre = true := by decide +kernel
def t15b : F15.chkReg 0 0 = true := by decide +kernel
def t15c : F15.chkReg 1 0 = true := by decide +kernel
def t15d : F15.chkReg 1 1 = true := by decide +kernel
theorem t15 : F15.chk = true := F15.chk_of_parts t15a t15b t15c t15d
def F16 : FamK := { kind := 0,raN := 1012944006011,raD := 222810137472,B1 := ⟨0,904,991,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-116816681354919936,182162253048974675,-265419373906320925],[0,0,5747508761606354,44295323077479746],[0,0,-9706055208555264,27159218897011968]],[[0,-52846409425185950,182307400817875950,-69418498170175],[0,-1754484825967921,-90225106392424504,-92885651316444],[0,2794261934036352,-33433997988498432,-18716051547648]],[[0,-107642847571697725,375546862789148550,-500885116621679975],[0,-5818327405144203,-176623296464144336,507035766800006542],[0,5136887719416960,-66589928925431808,155905155012182784]],[[0,116816681354919936,-129325760552098750,82974939169979175],[0,0,-4007194853335200,45744457632586814],[0,0,6908896742731776,6237346988391168]],[[0,-35985828220268900,17273486038189000,-724693960878073275],[0,-353411094526277,-11684590800054880,-318411523381237502],[0,2110680432272256,-3942848192704512,-34429068062448384]],[[0,-59801782326262575,1188866608896040700,-22868250064357634075],[0,-5192699789947826,-955709653219849274,18310397243879517354],[0,2369363001877248,-308814404915917056,5922107630351108352]],[[0,30957945567086225,-1020690830919950375,12551491038729046125],[0,-15435531795087192,440379200055461945,-6584252830053637585],[0,-5705722000382976,171181240847400576,-2393908435051575936]],[[0,41574468092436625,-3856323788804439750,80566811468455804250],[0,-51644607800400270,2054820966155581070,-53177070253062637160],[0,-15303045861851904,743382405800755968,-18063447784916911104]],[[0,79494998872097675,-7610465351380256450,221698758115221546050],[0,-90266193123887631,6143534348089523589,-182557544993502257436],[0,-27164343530173824,1983188248800640128,-58659461070999160320]],[[0,207223232427345125,-423494309629182150,1239765694216712650],[0,-9902201948182965,628541219147964438,-5131805454970386323],[0,-15104522029364352,181207474223503104,-1344021274219937664]],[[0,575754319206619625,-1711858361798640950,-67092798173686682500],[0,-512285122503891255,1066863243540467954,58420010728793998550],[0,-161775533704157568,368229847414750464,18536213910149674752]],[[0,115161682308571225,-15535926604366523350,195217277925723115050],[0,-46646566252781717,10363164142537768797,-80063966294950468966],[0,-18562535362929792,3510134640593852544,-31711269665769398016]],[[0,-1084448566102975650,29015876533037600975,-166432501883866587575],[0,931105517745462358,-24036524207917473062,147357994730333006424],[0,296355753269032704,-7712785469464428288,46584418072838151168]]],Dn := [[945332092692070400],[233633362709839872]],k1 := 0,k2 := 3,Q := [[19833856620050,274067836931600,138836996340350],[28341835393534,370651364715888,185771302632888],[5793063574272,74864206190592,37432103095296]],dQ := 2 }
def t16a : F16.chkPre = true := by decide +kernel
def t16b : F16.chkReg 0 0 = true := by decide +kernel
def t16c : F16.chkReg 1 0 = true := by decide +kernel
def t16d : F16.chkReg 1 1 = true := by decide +kernel
theorem t16 : F16.chk = true := F16.chk_of_parts t16a t16b t16c t16d
def F17 : FamK := { kind := 0,raN := 1205247874231589,raD := 220804846234752,B1 := ⟨0,1356,991,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-115765331222725656576,179560128209986503065,-224482731914653776668],[0,0,6497898418039646727,1690453172955555563],[0,0,-5992864331657404032,9471423879239687040]],[[0,-51235482575791825761,81368913926808310160,-50362890751253798],[0,-3774880137073553474,5836198805305699486,-47381768264681834],[0,1322621028946164480,-2132533204935234816,-7507364771981568]],[[0,-94165467559431231704,161529118475586529168,-1365202207430552301368],[0,-13412745641531634781,22215046444745459240,622230263306110668593],[0,1125000691566061440,-2089697064765692928,181016916967480863360]],[[0,115765331222725656576,-128332309552352476795,143010902515440730486],[0,0,-2731132987596421795,-7622951969934202434],[0,0,4668918473633831040,-7354126208694650112]],[[0,-26124107309036236393,-261829005097610696311,1510526518384197363923],[0,-5449273935441262617,126552765239028137116,-1023601087145938829683],[0,-36432799628734080,36172249910177072640,-267874919330845257600]],[[0,82565580004876144969,-301709845499897019049,-21199740999841909245351],[0,-78808019013546878894,159448189018143713260,11232394763918371634211],[0,-19251974543208026880,44428584720586919424,3127580308274064140160]],[[0,128145090980211946372,-789577357898194788701,-5852654016675986038172],[0,-62405040318909711564,312145237538733549833,3305756668513034177674],[0,-17797753825905950208,95067305741526238848,904742116520894216448]],[[0,-68898624238617424090,-6683816889343851979252,124905669923373370747091],[0,13674054330954054193,3802084157437358724222,-69961782616470768532193],[0,5560086833037290112,1038646124252112280320,-19190014274501246886528]],[[0,-142968203542847276179,17386282619375091716625,-126052161424107543402727],[0,59434175878406345857,-9056033176152077159997,65246343233401137345034],[0,17801507508291940992,-2533552121716558121088,18285651721511030208768]],[[0,183615435760913548017,-179214157047434411757,1831514402587313445476],[0,4924617103259726943,108825161706712623202,-1029751070254377724256],[0,-6475102115834102400,29236769689943512320,-282170929100314275840]],[[0,44493424287830502107,-2455167932369149254027,57837040441857113574923],[0,-33583354538675372782,6811155272786041834963,-97961255067148458187144],[0,-8582684373144810240,1473511774303068249984,-22108940185619164959744]],[[0,25858059864415482634,1609689955427964977972,-39138789190575544821416],[0,4281065688571949047,-4593580656793303007953,64332339838947887161911],[0,-188346533838243456,-991890035647364840064,14566247300654575344000]],[[0,77829278583356059531,-4897822876077514167677,109604568638845146714338],[0,340237011796271518162,5948402977699425310157,-152129477634393147209347],[0,65452297349982596352,1398866046375255519360,-35138976630248390580096]]],Dn := [[1148028663747537010688],[231530662445451313152]],k1 := 0,k2 := 3,Q := [[15327836315598982,205830944809472044,100725781502507596],[16229413260657084,192599983345894770,94763536529363668],[2649658154817024,30471068780395776,15014729543963136]],dQ := 2 }
def t17a : F17.chkPre = true := by decide +kernel
def t17b : F17.chkReg 0 0 = true := by decide +kernel
def t17c : F17.chkReg 1 0 = true := by decide +kernel
def t17d : F17.chkReg 1 1 = true := by decide +kernel
theorem t17 : F17.chk = true := F17.chk_of_parts t17a t17b t17c t17d
def F18 : FamK := { kind := 0,raN := 1507378420643621,raD := 220804846234752,B1 := ⟨0,1017,991,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-463061324890902626304,720592349971980274635,-914101465149315732035],[0,0,9501598880209718291,28569693169774797684],[0,0,-16500525354276782208,27352421132176138752]],[[0,-216211372113134464895,249428667382313518505,1041308702508058075490],[0,-845133507617648582,-90233048768034642337,631277542462666803699],[0,5267962021468713216,-20493560193586037376,73764495786489835392]],[[0,-436838585354449390235,297413395921342508010,4807121532303583933295],[0,81339525277552145839,-2651307505084154562249,20660795752630266491877],[0,23769862502017287552,-426493613501119112832,3145533067102026886272]],[[0,463061324890902626304,-504411711330791387130,577490319713384315570],[0,0,-8690659575157285398,8597607752008379947],[0,0,11227926431037139200,-13068334824403797120]],[[0,-131386989543340868495,-715961374540180772460,6478107386864614258820],[0,45516800537400612408,-1110533866591945369521,9810917176134312737922],[0,10476748344146512896,-157643399164454955648,1388864690865052427520]],[[0,-245142745021902998845,-43521390226932636730,2776224369643881950950],[0,1326647505928048663573,-39456806384913951087473,314584050548124659358670],[0,215813111075922961536,-6235422208928665094784,49653531749960640602880]],[[0,45041300112241191290,-412589875989388829525,-3551656409374752499305],[0,693109841341553586214,-14052632756158382092485,70880930644956562244072],[0,108427102962959908608,-2210839656408773500032,11292109983740656911360]],[[0,-37095300638311909730,-1840877693524187084955,2759990111576629457805],[0,-1926956704165059203708,54370294823212771042852,-372943496385801167385212],[0,-303646408445106255360,8639712965610937047552,-59016086033325513291264]],[[0,-110477052812368033335,-234011640273613878685,3843001341562840999035],[0,689141122677969564789,-21597633038875887040286,225025231368398131681486],[0,111685078469153674368,-3407857394208222948096,35471289469465615983360]],[[0,712903394081595822155,944211885799996416765,-12034070917762154193140],[0,13600385701123479263,-643747900912250222971,13842249087955076072736],[0,-15660583719199785600,-125339208550618268544,2488537741738910404608]],[[0,-69530289348876266140,-14032643452815096392430,192115674926058951326095],[0,250720981545768188001,56540920942206217993462,-143831434602440161756058],[0,41365800698464674432,9287383481512713717504,-27533442686045390545152]],[[0,1405532475511093250625,22245159404528432499775,-482741709296060470116645],[0,-1054216386765866886905,91008340717965998616225,-1342499012132977551919042],[0,-201742543054459625088,13828957396982422471296,-200134070279626413016320]],[[0,2451634202666663872710,7684619676888131015520,-467963608717493423814825],[0,-2289105573873832572074,-187626690962807801069008,2786540299658471131405195],[0,-423062526995477301504,-29848098819422896097280,452129199009709333916544]]],Dn := [[5859342014328319508480],[926122649781805252608]],k1 := 0,k2 := 3,Q := [[61466943891154780,174364956107235795920,-2082617405016116150980],[68388405130431378,106131495692502929412,-1262555084925333607398],[9273803541859584,12418947771627391488,-147528991572979670784]],dQ := 2 }
def t18a : F18.chkPre = true := by decide +kernel
def t18b : F18.chkReg 0 0 = true := by decide +kernel
def t18c : F18.chkReg 1 0 = true := by decide +kernel
def t18d : F18.chkReg 1 1 = true := by decide +kernel
theorem t18 : F18.chk = true := F18.chk_of_parts t18a t18b t18c t18d
def F19 : FamK := { kind := 0,raN := 1733976330452645,raD := 220804846234752,B1 := ⟨0,1193,775,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-28941332805681414144,44169328149055993145,-50413593396667437719],[0,0,934950955301047804,-137862451881941230],[0,0,-689794339637365248,913690453719403776]],[[0,-13612043639098895296,20543080649513158657,1021227987713884201],[0,-341304097010360598,-1438813457014729227,17691343760483252167],[0,205348506998319360,-575638234133998464,2387121192643903872]],[[0,-27616992163772925690,39219051305590757964,23070985223234172490],[0,-698700766940819993,-1658970953246334271,27736405135032486539],[0,415775525460038016,-951006472733076864,3345414225302727552]],[[0,28941332805681414144,-30558908083864433118,29766604017084821846],[0,0,-593867663136921958,86715716969886808],[0,0,484445832639045888,-538763824812794880]],[[0,-8218531118931131678,-16144818934541914936,-25170266285418675307],[0,324019498073404248,-20629741534843018114,320619484338239638378],[0,196074703456459776,-2507018224149374208,44069556040609212672]],[[0,-14449807775283894100,-26801958062290620652,353913134616571277696],[0,-617596788401019530,21507360570794701332,-197659306655942858673],[0,183268022374844160,3420708677868777984,-33427424866632870528]],[[0,2549011034516372330,-59757261233381910814,372194576813166406636],[0,2512511200973809486,-60076437483522884305,337102672841269708345],[0,294553664877159168,-7065092664973359744,38961677532660694656]],[[0,-10881192326960972838,4763565844121679246,-9525508114336023223],[0,18345626903005661855,-624863230712391654724,5839578236135971683545],[0,2696247977372556672,-85069041499170433536,794354487328215944832]],[[0,-7901934207000754223,20004054112277849349,-467767878442364351590],[0,7440987957348947921,-275806814440721688096,2950850859465996859814],[0,1158121418501274240,-37879512981264175104,409965266736216751872]],[[0,49387494687231547711,56545832044672748732,-1438814443828330058338],[0,141188292907081638,-97363158489464637989,1579034706026179499306],[0,-894259627250745600,-14287177575619628160,241359569370745063680]],[[0,-12637899294697733896,-103043365176847517623,2317202022748764627987],[0,161854702667029706913,-6076133559271296420612,70370343495651185075943],[0,22245867453305029248,-824443784529471834624,9527455979434756411776]],[[0,5507162693681232448,59525090164632967347,-1378980874621303389881],[0,123497651728603956260,-1291171274841451639943,-16355480625900916878277],[0,16693729594732190208,-176699299004206522752,-2198827872773602991232]],[[0,12858705346095330480,81664143965056695431,-3270449347388613780688],[0,-493262674225270929570,15326942972582454392869,-90978362406374182299763],[0,-67321189568513537280,2082942423714525629568,-12312500184110926131072]]],Dn := [[425610158364496756736],[57882665611362828288]],k1 := 0,k2 := 3,Q := [[3247147814670538,207817460138914432,-2042455975427768402],[441609692469504,2979920383853567298,-35382687520966504334],[0,401423210454779136,-4774242385287807744]],dQ := 2 }
def t19a : F19.chkPre = true := by decide +kernel
def t19b : F19.chkReg 0 0 = true := by decide +kernel
def t19c : F19.chkReg 1 0 = true := by decide +kernel
def t19d : F19.chkReg 1 1 = true := by decide +kernel
theorem t19 : F19.chk = true := F19.chk_of_parts t19a t19b t19c t19d
def F20 : FamK := { kind := 0,raN := 1607251837658859011,raD := 171123755831932800,B1 := ⟨0,2122,919,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-358872526790449535385600,544784787557432212341943,-602675960385890818834827],[0,0,11779171705818889816680,-7144546607531995776916],[0,0,-5564944539654454656000,6818254927367530483200]],[[0,-169356484069585233141245,238292082625857754204767,-85214637745601986216],[0,-4112874830357955784257,-7968583718232686801917,91072691300043991887216],[0,1679237415978756566400,-3909664449492168681600,10242783529076169676800]],[[0,-343809107814349413636729,468741375199200639892440,123299494058047102484108],[0,-7619533400196312742189,-22068969635136134762984,258352698139520920942548],[0,3491095742727261052800,-8409705856604505523200,27494111602004979110400]],[[0,358872526790449535385600,-375443520387444408126808,364199753274904174624129],[0,0,-7674094872858224930867,7420063574285354165371],[0,0,3885022628652370358400,-3771396454779966979200]],[[0,-99687430952716637839221,75072574163915606963685,-3331635170249841112194341],[0,731734435756471550328,-160125858176470010080747,1753587138741142572433910],[0,1342979235769008614400,-18956576299794019785600,239335396144099533408000]],[[0,-184623599435685674707408,2781649246410007692908,-624166787687339691179980],[0,-1692284472078812557348,-116738620857682012264942,2994364214798425119670676],[0,2144522908085781849600,-13163181546103934841600,344628869850022776844800]],[[0,34244110854054055317944,-950757973607198274923244,6852621830640289066438467],[0,5704387372208658931398,-39209690690095191552144,-913340359093239453702829],[0,208428734603294150400,7614322639497681868800,-189372222030094281859200]],[[0,-124767924869198993853723,-1244847383676908415388159,17048054122594771048406459],[0,10813681860794541589397,21822427129466280705318,-4946324115701808178077807],[0,2793937561467966825600,18196957947656070086400,-771842919883315482633600]],[[0,-90007961118792097940650,-118665948130629994483613,1204155872463423724077408],[0,2241760765452177344375,-111534831883371247052397,-1843574728679814722591931],[0,1390380516134454000000,-11042102592567127785600,-222550038058301076988800]],[[0,553216471624367580299494,-272303374916071146953228,3962266096886168611185849],[0,10458528706906976578479,97461433432866046158692,-1420762995438078364253245],[0,-5820090059599866460800,14403828775885447641600,-209882430909086419536000]],[[0,-13736295266599091599497,-1819178825182668373557889,25007633879519906573394709],[0,-11869400520750383751235,-283862890945803764178133,5176294169097377679700083],[0,-1161074683319664048000,-8916061050111194678400,265849824243966697238400]],[[0,-11231593592862290361791,1198735612826819540597026,-19319664849988115738852090],[0,432368358316257382682037,-9958392075372457367773157,57532713402598215910578811],[0,48764623328158394217600,-1135044535448801253993600,6714246079696637559292800]],[[0,-70525764564203843842017,911580543903657761760438,-11314831555350186330505311],[0,1421480564492621527802138,-37299151637988143516137541,252074071087022075688871620],[0,160746469030772731142400,-4206056099429507081116800,28490431755684774897216000]]],Dn := [[6382430284909453449887744],[717745053580899070771200]],k1 := 0,k2 := 3,Q := [[30433799194857852220,368248970257780011862,170429275491203972432],[15595994794581796888,15386133502958656826924,-182145382600087983774432],[1368990046655462400,1725611953809210355200,-20485567058152339353600]],dQ := 2 }
def t20a : F20.chkPre = true := by decide +kernel
def t20b : F20.chkReg 0 0 = true := by decide +kernel
def t20c : F20.chkReg 1 0 = true := by decide +kernel
def t20d : F20.chkReg 1 1 = true := by decide +kernel
theorem t20 : F20.chk = true := F20.chk_of_parts t20a t20b t20c t20d
def F21 : FamK := { kind := 0,raN := 1840189048683852832709,raD := 157262731609546243200,B1 := ⟨0,46963730630702085691,157262731609546243200,0⟩,B2 := ⟨0,1,12,0⟩,mode := 0,N := [[[0,-329803852120423123019366400,437632582946064168029364415,196292134160898731288586979],[0,0,206614841061412650412391208,-2381687674154714274749349947],[0,0,14957572928847162283238400,-214189166985764620952265600]],[[0,-88675052198449993577515951,-593577999938300457614710858,-93362557192591224688777],[0,-231125184201784017610777299,2704313021923106782807870485,-316496834461562283167576976],[0,-19926917984977214022115200,246157849592816400362448000,-28254451411897516238284800]],[[0,-298337409172400939873420240,-176213899691442980741366597,5439244450636829740737681423],[0,-78651053043129096537689661,2097869999856000293868685832,-18199270668578362823648492581],[0,-4643811201698291015452800,188691373996250840811033600,-1668087209547041487538588800]],[[0,329803852120423123019366400,-348971623209077207089537336,397085048201553511239057453],[0,0,22259575877481906037354298,-270624477344376772461196568],[0,0,4768520547864661186310400,-27324714142621878848486400]],[[0,-84709785854289185147809592,-593391274823915275165333304,6727711155971172288312403947],[0,-10051531243547999374798617,798695967568580633108755684,-17949827386228714580351085136],[0,-222212239764288841641600,76032756427656979477363200,-1656087276811575061451212800]],[[0,-169694374707107506730552188,33677459781282245916981862,558057950820726694319908982],[0,9308033407682334009094956,-787887050210040629137954566,3663453526141341963926609565],[0,2183435765666940040588800,-70606877661664414994476800,322606408682849020106832000]],[[0,66350831683323416398631594,-1756096854062154564004562100,24883895945176095930104067175],[0,-109861966889153861535112261,4565347908583614135897683068,-79589757331612774313188647912],[0,-10336722085963865019292800,421566656014593355926566400,-7303685106642100848960537600]],[[0,509773654733011119438411292,-17254552627915461240617054886,189451966924010241430597087602],[0,-1999572206121127101464543059,60380196432675248116138326105,-664187760982630001238056028888],[0,-182574325524834320589283200,5527949355630082424304144000,-60805168421043637800030182400]],[[0,-13394884620612522123272836,-3835402550221279794323692411,87920809568487023775769832688],[0,-211095993072298611690196804,13504546564195996235606774761,-301984222595202344806610942709],[0,-18738798047667092154739200,1236183988709215876138972800,-27660312969139382141021443200]],[[0,529452015608453318891209931,-1238202418411070887097938318,17443803816017892290300339192],[0,-88674438595627851076043839,12147447334412330957843298763,-145593637787293558601966945459],[0,-12136122261040293133987200,1094329545017309754755222400,-13136871674036952739448803200]],[[0,1227236721835148615896284793,-69873964664658404611646705090,1494074839062704974794589160609],[0,-2527767087756650494970970713,95825240199639169028855829710,-3536734408226974531906872228657],[0,-235446999468353424830582400,9111675286644505598551008000,-327649065378361688846540073600]],[[0,-621424703789252949687921930,31623707240870964616952078843,846707728124422304573556320879],[0,1449990137785268111733442907,205547456467904282571674579147,-6370361114931340606877910101305],[0,134400347476345239002313600,18098169910716007216153545600,-575461047157710294391543824000]],[[0,-543606131590386724369970746,116775496102717436929554296687,-4765411342997877518241925034361],[0,347309291521441688509242590,242883700896746227859999382368,8249513673445291084472328191449],[0,35338508419981136309472000,20752697040047824086938726400,774454076166979777162376515200]]],Dn := [[7388508435530455548623323136],[659607704240846246038732800]],k1 := 0,k2 := 3,Q := [[28184922926065275377744,401635151696430174132852,186725114385182449377554],[4501534525778922322063586,-104001740848031471194647940,632993668923124566335153952],[401649016530781105132800,-9287936928859801123392000,56508902823795032476569600]],dQ := 2 }
def t21a : F21.chkPre = true := by decide +kernel
def t21b : F21.chkReg 0 0 = true := by decide +kernel
def t21c : F21.chkReg 1 0 = true := by decide +kernel
def t21d : F21.chkReg 1 1 = true := by decide +kernel
theorem t21 : F21.chk = true := F21.chk_of_parts t21a t21b t21c t21d
def F22 : FamK := { kind := 3,raN := 0,raD := 1,B1 := ⟨0,1,12,0⟩,B2 := ⟨0,1,12,0⟩,mode := 1,N := [[[],[0,-16384,8192,-4102,6064,-5290],[0,0,3986,-69843,1647738,-29941343],[0,0,9425,-947897,43515473,-582896676],[0,0,-8781,491922,-22170429,298934335]],[[],[0,-8192,4102,-6064,5290],[0,4066,44863,-2284422,43693147,-102974],[0,3261,481425,-23689925,381411154,-1184203],[0,-1623,-252441,12416826,-201629525,617845]],[[],[0,-16384,10910,-145754,7412382,-74265242],[0,12156,-815713,30290687,-728467719,6961844103],[0,9686,1320605,-40210961,3124945850,-46667229299],[0,-5834,-457738,12551028,-1381282543,21602436779]],[[],[0,16384],[0,0,-8072,24724,633610,-13788696],[0,0,-12928,463424,-19862135,201046484],[0,0,10530,-237893,9772665,-97076068]],[[],[0,-2912,-103082,-601044,90935186,-1026878310],[0,60666,-5978531,381745780,-10040467589,78660796379],[0,-457009,37502396,-2120034185,53422881220,-426044632004],[0,213702,-17243680,964655778,-24212690611,193485476696]],[[],[0,-5610,-265202,10716902,-140277998,779332340],[0,485755,-34675325,990049355,-17419386187,150939600746],[0,-5870045,424400821,-12452672903,226704419183,-1951641705284],[0,2814285,-203498429,5977484500,-108979828295,937988535913]],[[],[0,1462,3381816,-136477824,1732079368,-5174164432],[0,-36123,-33244146,-184913134,52172466972,-586168940138],[0,4882436,-346225183,25675064299,-672537946900,5261651349323],[0,-2432370,181000901,-12774244138,323009346786,-2483636669073]],[[],[0,-6110,-265540,-24435500,1113661088,-13228862898],[0,577889,-67067310,3614438816,-81078747024,652465464543],[0,-8555393,1164442904,-58716305365,1005446775612,-6362553016011],[0,4133988,-565421432,28457597416,-482592908686,3019813749732]],[[],[0,29540,-2391300,69383678,-1090282286,9492293864],[0,-1516016,121835022,-3664047437,53904518811,-419927381924],[0,13975621,-1164798816,55013290859,-1013767379798,7302381974318],[0,-6612499,552239565,-26599306530,493543845482,-3547395678411]],[[],[0,24686,34538,-714088,19065010,-130368774],[0,1481,-371559,22379488,-588183157,4353063199],[0,20464,4395333,-188156322,4170774096,-29259194148],[0,-13688,-2109094,88572550,-1940724385,13557627371]],[[],[0,284586,-17253804,446357256,-6117090878,38991697696],[0,-9255567,554437210,-14281666896,193675177235,-1211084164860],[0,88958605,-5326765824,138709414488,-1884522265684,11552614178488],[0,-42200984,2526930335,-65840085177,894606974893,-5478410010241]],[[],[0,478786,-46724994,1919831050,-31939362702,183771565186],[0,-15488451,1538476065,-63582940897,1065282525117,-6164291305709],[0,143990127,-14410879026,594809350468,-9898671369733,56902170602154],[0,-68182799,6826661121,-281748918891,4687007473925,-26932983920298]],[[],[0,-1074682,105040910,-4021532464,65641064282,-388502098636],[0,36113787,-3532755243,134870900190,-2191343893613,12917076929206],[0,-349343083,33917924402,-1283054507019,20551245510484,-119505644852082],[0,165777430,-16088903504,608312220020,-9735991914874,56572115956069]]],Dn := [[32768,32768],[-16384,-16384]],k1 := 2,k2 := 3,Q := [[40,512,6148,73784,205948],[484,6096,73174,878076,2368406],[-252,-3176,-38124,-457484,-1235690]],dQ := 2 }
def t22a : F22.chkPre = true := by decide +kernel
def t22b : F22.chkReg 0 0 = true := by decide +kernel
def t22c : F22.chkReg 1 0 = true := by decide +kernel
def t22d : F22.chkReg 1 1 = true := by decide +kernel
theorem t22 : F22.chk = true := F22.chk_of_parts t22a t22b t22c t22d
def P2_0 : PieceF := { inf := false,bx := ⟨3,5,3,0⟩,L := 2621440,w := 41,d := 2,tab := [[0,0,-817770,185255,0,0,-1360660,288930,406525,-91745,-304770,64560,-352535,80240,-684360,119300,473385,-72735,-10995,9570,-92790,34435,-210455,11210],[494980,-83055,-56155,22590,0,0,-216435,12690,237225,37920,-17205,40275,-65915,56400,-3130,-18355],[-145235,163905,-185465,97020,0,0,-5,5]],bc := 1,bk := 1,bQ := [5910,-3530],dQ := 2,md := 1,an := 262144,m := 2}
def c2_0 : P2_0.chk 2 = true := by decide +kernel
def P2_1 : PieceF := {inf := false,bx := ⟨5,6,3,0⟩,L := 1572864,w := 43,d := 2,tab := [[0,0,365513,-107049,0,0,761341,-217599,-180087,51921,218263,-65526,508277,-212547,635507,-179481,-349249,86676,42022,-19185,5968941,-2986056,433583,-110496],[-350967,87858,132731,-66558,0,0,448971,-118431,-514848,104220,-132688,9627,325825,-218436,221161,-47994],[-709266,111978,-331440,27549,0,0,-2,3]],bc := 1,bk := 0,bQ := [-10678,6414],dQ := 2}
def c2_1 : P2_1.chk 2 = true := by decide +kernel
def P2_2 : PieceF := {inf := false,bx := ⟨4,5,2,0⟩,L := 524288,w := 36,d := 2,tab := [[0,0,96272,-22685,0,0,207281,-48435,-48136,11342,55775,-12862,54226,-12825,181504,-42650,-101298,21890,13269,-4593,13480,-5862,220519,-64381],[-109806,25596,3122,-1153,0,0,133645,-29768,-175140,36708,-53011,8498,-55467,8925,87020,-20235],[-246364,42620,-122091,15518,0,0,-1,1]],bc := 1,bk := 0,bQ := [0,2],dQ := 2}
def c2_2 : P2_2.chk 2 = true := by decide +kernel
def P2_3 : PieceF := {inf := false,bx := ⟨5,6,2,0⟩,L := 1048576,w := 40,d := 2,tab := [[0,0,154361,-29834,0,0,335881,-64522,-77180,14916,98535,-19638,248086,-70440,305885,-60098,-162889,28498,19982,-5320,4127974,-1376432,230307,-42634],[-167251,30142,72969,-24034,0,0,242155,-46826,-267661,41762,-69139,4738,293503,-115618,139775,-24982],[-417154,56692,-212976,20356,0,0,-3,2]],bc := 1,bk := 0,bQ := [-2,4],dQ := 2}
def c2_3 : P2_3.chk 2 = true := by decide +kernel
def P2_4 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 12884901888,w := 49,d := 3,tab := [[0,0,0,2147483648,820964106,-224124654,0,0,0,4831838223,1500737862,-204733839,-1073741824,-410589429,112062327,1464569217,151522140,-495598218,1252698810,590617920,-859897587,4508893413,1088912940,-1939868277,-2591030304,-1170227466,1032348381,450669351,-921649917,-67812288,-28544220,2018066721,-6536993805,4129027053,140202882,-3505609587],[-2584389423,-1269891519,1178727483,353117268,-1352637519,958029477,0,0,0,4209745386,-1051595535,-741311715,-5160173184,-1491514881,3118199199,-1765762833,-1214535375,1078119969,914265978,-17900404554,26134221108,3479474391,-3780802614,1601871600],[-11175198192,6625418241,-1883599344,-8459669898,15833754390,-22073058864,0,0,0,36,111,330]],bc := 0,bk := 2,bQ := [429504],dQ := 2 ,md := 2}
def c2_4 : P2_4.chk 2 = true := by decide +kernel
def P2 : List PieceF := [P2_0,P2_1,P2_2,P2_3,P2_4]
def c2 : chkNF 2 P2 = true := chkNF_of (by decide +kernel)
  (by simp only [P2, List.all_cons, List.all_nil, c2_0, c2_1, c2_2, c2_3, c2_4, Bool.and_true])
def P3_0 : PieceF := { inf := false,bx := ⟨2,3,2,0⟩,L := 4718592,w := 45,d := 2,tab := [[0,0,-1664136,437931,0,0,-3723336,1080927,554706,-145980,-764712,176481,-383958,18072,-1975581,473589,764496,-170136,-127827,6858,4656060,-1915902,-747540,84141,662589,-87057,169317,-44991,70348887,-28104345,-232596,-31338],[773325,-174213,-11511,-46026,0,0,-913563,149688,652653,-83808,156969,-47556,955512,-362790,-238014,-30348,382122,38475,114534,10692,3871233,-1398465,39690,-70758],[215523,104310,183078,-18288,0,0,46188,-73665,-304587,282177,-137862,110151,54891,45459,97398,-49950],[-863685,414756,-452880,185499,0,0,-9,9]],bc := 1,bk := 1,bQ := [54,18],dQ := 2,md := 1,an := 262144,m := 3}
def c3_0 : P3_0.chk 3 = true := by decide +kernel
def P3_1 : PieceF := {inf := false,bx := ⟨6,7,4,0⟩,L := 1048576,w := 47,d := 2,tab := [[0,0,227091,-77710,0,0,465995,-160222,-75697,25902,168993,-58270,217760,-87416,420497,-144570,-137607,39722,108215,-40038,762385,-416598,383695,-135674,-194635,46534,39932,-20816,11668519,-6670250,288549,-95686],[-138874,40472,137169,-58106,0,0,359839,-122250,-193399,45582,58667,-33462,220679,-127514,294013,-99298,-223416,31016,-19494,-13540,1030881,-617010,199842,-63168],[-250179,46150,28055,-42542,0,0,206348,-67164,-293089,30938,-80364,-12204,47511,-86954,100773,-28890],[-340644,7256,-146035,-17382,0,0,-1,2]],bc := 1,bk := 0,bQ := [0,8],dQ := 2}
def c3_1 : P3_1.chk 3 = true := by decide +kernel
def P3_2 : PieceF := {inf := false,bx := ⟨14,17,8,0⟩,L := 2097152,w := 52,d := 2,tab := [[0,0,364070,-102760,0,0,750489,-213532,-121357,34252,273921,-77100,343677,-112124,690130,-196568,-236721,59820,173514,-50488,1254627,-563796,646552,-189744,-355316,79856,57220,-21712,21517748,-10125584,498217,-136764],[-246643,64900,212036,-71136,0,0,602693,-169452,-365263,84660,75905,-33676,341400,-160400,503681,-140124,-452854,79480,-69766,264,1724689,-837148,346622,-88216],[-498452,100528,3536,-37104,0,0,355736,-92912,-619970,95208,-200554,9992,-2455,-83212,179881,-40604],[-756057,71420,-344271,4356,0,0,-3,4]],bc := 1,bk := 0,bQ := [2,8],dQ := 2}
def c3_2 : P3_2.chk 3 = true := by decide +kernel
def P3_3 : PieceF := {inf := false,bx := ⟨17,20,8,0⟩,L := 4194304,w := 50,d := 2,tab := [[0,0,586205,-137768,0,0,1226363,-293784,-181294,39280,454264,-107840,439066,-105488,1191380,-294304,-392563,82840,335325,-88488,312488,-87680,1496543,-433720,-625549,123688,375617,-141000,503542,-206128,5894139,-2213912],[-423859,95960,271527,-67448,0,0,1078533,-267176,-686212,148448,100262,-36528,78104,-32256,1048497,-277640,-968017,190536,-30747,-35304,-79987,-25768,1393193,-443336],[-992163,200024,-158285,9832,0,0,787926,-204208,-1314531,228760,-390407,26680,-438589,40424,547357,-150376],[-1652387,213976,-743744,42944,0,0,-9,8]],bc := 1,bk := 0,bQ := [-84646,39856],dQ := 2}
def c3_3 : P3_3.chk 3 = true := by decide +kernel
def P3_4 : PieceF := {inf := false,bx := ⟨40,49,16,0⟩,L := 1048576,w := 50,d := 2,tab := [[0,0,115772,-22068,0,0,237374,-45584,-38452,7300,87193,-16198,83834,-15808,219872,-41932,-81978,14808,54576,-9908,47982,-9364,215035,-42838,-136646,23944,22145,-5070,19099,-6830,417687,-112118],[-89092,17320,47752,-8528,0,0,195572,-36604,-141455,25502,6144,-964,1609,-386,170899,-31870,-216030,37852,-43771,6806,-54606,8324,160991,-33062],[-211993,36274,-55474,9512,0,0,127892,-22548,-303901,48182,-122502,17692,-129538,18884,77027,-12930],[-410712,53600,-210925,21654,0,0,-3,2]],bc := 1,bk := 0,bQ := [-832,336],dQ := 2}
def c3_4 : P3_4.chk 3 = true := by decide +kernel
def P3_5 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 12884901888,w := 56,d := 3,tab := [[0,0,0,1610612736,623157195,118352046,0,0,0,3266015106,1241112663,602733189,-536870912,-207790647,-39450681,1352817147,367255986,-82559415,1207959558,4830501009,-12864319797,3406124556,141920313,1611141990,-1192406700,-601254798,378921486,1419537324,-2665229565,4914059982,696434409,93967250400,-279893413995,4281433611,-2053159962,741065565,-2129286999,-56581461,-1159312902,1664004786,-7907173101,14120823552,-9995940,2758573036344,-8272844379813,3939895803,-1971113931,1585011606],[-1234803090,-250696149,-310571604,836717595,2881314366,-7111921989,0,0,0,4060479846,-5892616530,14851685937,-1934691714,-1399005666,1350944481,2146003314,-11061779742,20661932172,1313209149,20815526994,-67717834803,5275860591,-14864990646,38507203995,-2712435741,-192449097,-5816742183,2624458896,-20813497740,39880559829,35098171086,68614725399,-521588643483,4656938541,-11088776466,23277945906],[-1512416517,-13118929623,23515943115,8206214928,-50501786421,94781900850,0,0,0,5914705962,-19974413286,42344249496,569315118,-38445330009,67409808066,4792422525,-47888732550,102056391816,68710591512,-392721100182,564541708863,5395637388,-21052620255,38281976805],[-1887972930,-57133939707,133678739181,2015614578,-66077438709,213458664771,0,0,0,18,54,165]],bc := 0,bk := 2,bQ := [429492,-6],dQ := 2 ,md := 2}
def c3_5 : P3_5.chk 3 = true := by decide +kernel
def P3 : List PieceF := [P3_0,P3_1,P3_2,P3_3,P3_4,P3_5]
def c3 : chkNF 3 P3 = true := chkNF_of (by decide +kernel)
  (by simp only [P3, List.all_cons, List.all_nil, c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, Bool.and_true])
def P4_0 : PieceF := { inf := false,bx := ⟨5,7,5,0⟩,L := 3670016,w := 49,d := 2,tab := [[0,0,-1289309,356041,0,0,-2953748,885500,322329,-89012,-686161,169687,-768033,197407,-1629145,394415,473522,-114331,-195125,29421,-243096,28637,-325934,-78365,488593,-90881,-36813,48881,411943,-201866,2467983,-1171548,470449,-68334,1322734,-496895,2633134,-1094478,22172570,-9313850],[457219,-108745,-269087,45290,0,0,-801563,117054,426846,-68180,68376,-45024,24983,-36407,-92008,-114009,287595,5264,264831,-82789,234528,-92939,666638,-369383,151823,58016,539798,-171801,502369,-184905,2053177,-875035],[255983,17262,170415,-59696,0,0,195762,-178605,20433,112546,206360,-49084,156919,-38066,415191,-222572,-248948,201481,172179,-24612,62118,2695,530348,-229467],[-235333,192696,48825,14343,0,0,344253,-160790,-556185,278418,-91280,60767,-145117,73591,241101,-98952],[-820806,310366,-314377,106281,0,0,-7,7]],bc := 1,bk := 1,bQ := [0,14],dQ := 2,md := 1,an := 131072,m := 4}
def c4_0 : P4_0.chk 4 = true := by decide +kernel
def P4_1 : PieceF := {inf := false,bx := ⟨7,8,5,0⟩,L := 2621440,w := 49,d := 2,tab := [[0,0,511744,-188335,0,0,1044999,-393210,-127932,47080,386192,-133080,414563,-154995,942583,-347120,-242835,81550,216208,-49195,386330,-168225,832363,-297470,-360432,114180,-189183,198945,776838,-446995,699298,-233995,-373641,73315,-156404,129435,4800527,-3001605,558755,-172700],[-242940,81075,309808,-117045,0,0,844775,-306875,-340466,98665,177498,-64570,341622,-172780,740961,-265240,-394882,83130,10868,7205,1173548,-733545,632411,-223565,-200119,-96815,-84776,22440,13305266,-8361640,469510,-153050],[-424857,100730,165534,-99785,0,0,625479,-220810,-477737,74880,-2629,-37765,343077,-258980,495157,-171105,-428526,-25510,-129562,-11520,1478764,-1018810,334068,-108070],[-542941,44990,-17573,-87205,0,0,348175,-117700,-555583,-31830,-194487,-42020,13228,-174695,177846,-56515],[-586089,-117165,-265065,-83350,0,0,-2,5]],bc := 1,bk := 0,bQ := [-32,30],dQ := 2}
def c4_1 : P4_1.chk 4 = true := by decide +kernel
def P4_2 : PieceF := {inf := false,bx := ⟨16,19,10,0⟩,L := 2621440,w := 50,d := 2,tab := [[0,0,408296,-124785,0,0,800497,-241995,-102077,31195,303665,-84275,301781,-85810,671219,-179965,-224791,70085,174076,-31385,168899,-33815,363434,-8590,-378022,121595,-15095,54275,-43673,64405,-1102355,883800,-522260,161375,-147713,100230,-203312,121820,-475929,465265],[-239595,78300,182991,-40510,0,0,566590,-135975,-379296,121560,44756,12915,50352,6605,401754,-57065,-529185,164175,-105912,69370,-106302,63120,112187,96405,-676804,196890,-258717,119945,-256820,108125,40575,109525],[-519218,158030,-91634,56290,0,0,307534,-26165,-671640,193075,-236914,101790,-233289,95940,169338,28095,-818888,213805,-371718,132380,-362779,119065,71680,51950],[-816867,212195,-360735,121150,0,0,95800,36350,-938932,202645,-468089,123140,-461029,114590,24648,36845],[-1001275,136875,-508166,64235,0,0,-3,5]],bc := 1,bk := 0,bQ := [24,10],dQ := 2}
def c4_2 : P4_2.chk 4 = true := by decide +kernel
def P4_3 : PieceF := {inf := false,bx := ⟨38,47,20,0⟩,L := 5242880,w := 54,d := 2,tab := [[0,0,657110,-167400,0,0,1310999,-338910,-164266,41840,526208,-129720,515598,-128920,1210163,-307270,-341249,83510,379173,-88270,359594,-88260,1096706,-271840,-576703,144770,211951,-42190,188041,-45990,967210,-231600,-831206,204040,19316,9060,101289,-47110,816065,-184850],[-366826,95340,363460,-85900,0,0,1094468,-271320,-560580,136400,193927,-39930,186926,-41740,963564,-231160,-820979,197910,4471,8310,7162,-3480,813493,-185870,-1095405,250750,-235683,70070,208004,-137960,635346,-132740],[-796227,185730,-12194,9760,0,0,811069,-185510,-1077047,240730,-228286,58440,-231103,53570,635842,-134780,-1385687,286530,-492316,113740,-430689,72810,430819,-77810],[-1383127,284530,-489445,104150,0,0,431814,-79360,-1691382,296280,-747114,129760,-739734,118460,211620,-28200],[-1937701,226390,-945848,78120,0,0,-9,10]],bc := 1,bk := 0,bQ := [-92,80],dQ := 2}
def c4_3 : P4_3.chk 4 = true := by decide +kernel
def P4_4 : PieceF := {inf := false,bx := ⟨47,56,20,0⟩,L := 10485760,w := 62,d := 2,tab := [[0,0,1037765,-216700,0,0,2063119,-438340,-259416,54160,864166,-177960,887274,-192040,1971884,-419440,-569547,119620,666279,-134340,1344066,-389560,1943378,-424680,-872581,171260,441984,-86240,11842738,-4179880,2159933,-519580,-1157299,202340,193194,-38040,301754848,-107754480,1783402,-406120],[-569642,119320,682978,-147480,0,0,1859163,-395380,-875517,171420,442936,-95760,763124,-217840,1765747,-380820,-1202946,217560,111488,-16080,2943817,-1045420,1709667,-382820,-1247270,141400,-155003,20180,25750587,-9174020,1403497,-301820],[-1236055,228100,318231,-103860,0,0,1593666,-343160,-1639491,278660,-117503,-6220,662111,-293860,1394636,-301760,-1964635,267300,-551082,64920,3169219,-1261140,1032944,-212240],[-2168968,338480,-354906,-17240,0,0,1050196,-220160,-2711770,344200,-1051315,99700,-507290,-102200,579177,-111420],[-3395611,291060,-1627099,71540,0,0,-27,20]],bc := 1,bk := 0,bQ := [-202,120],dQ := 2}
def c4_4 : P4_4.chk 4 = true := by decide +kernel
def P4_5 : PieceF := {inf := false,bx := ⟨56,65,20,0⟩,L := 2621440,w := 62,d := 2,tab := [[0,0,214204,-37905,0,0,425162,-76765,-53550,9475,184717,-32915,202098,-39410,421076,-77820,-113102,19415,154729,-28480,558616,-155320,465441,-94070,-166009,25255,128976,-26345,7681780,-2354275,705987,-171040,-174488,14760,99664,-24555,228090616,-70175045,561272,-130015],[-107213,17410,171294,-35005,0,0,415413,-78835,-164713,24635,136120,-30325,333478,-92435,436088,-88385,-193091,20120,102654,-27755,2032474,-623330,515928,-116710,15773,-61210,73047,-28890,20770724,-6364930,439028,-97835],[-226277,30190,199832,-59465,0,0,426769,-89555,-269964,25980,104060,-40875,670396,-216195,431321,-96020,-196658,-20940,22535,-31400,3179205,-995375,347287,-77040],[-350804,25930,192288,-85810,0,0,362268,-81960,-393791,1670,-54412,-35960,444863,-189410,224488,-50310],[-551182,-12935,-215471,-36280,0,0,-9,5]],bc := 1,bk := 0,bQ := [-8,10],dQ := 2}
def c4_5 : P4_5.chk 4 = true := by decide +kernel
def P4_6 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 21474836480,w := 60,d := 3,tab := [[0,0,0,2147483648,829325025,293764355,0,0,0,4066494565,1581151080,1644722270,-536870912,-207420735,-73441090,1899080695,697577335,-154137120,1795463670,629432055,121417455,3964046505,1370345495,2106944810,-1186003515,-308425555,-276250515,1699327000,525363830,-1022963055,1566976015,26619620,-269607080,3855075090,1715548695,2359138715,-1975279625,341913835,-2188702330,1701346150,965931005,-5076343295,2191046880,-147950025,-9471888355,3948017790,3278566780,1382008590,-3071306635,6508651260,-18651458140,1267468630,11274798210,-32260144290,1138576180,77257682945,-235715198060,9264288405,-23334451940,46520174425],[-1154381705,-535911515,87823225,1732126845,-495613260,705002235,0,0,0,3876440880,1519837160,2709502900,-1671630425,-1726047465,1319056510,2826479205,-6838678140,6960089020,3458546955,-10595926625,11465818275,4126571840,2609674975,2257919055,-1285394765,-5960388790,4149252265,6953767525,-23498195395,18946365185,17508517595,-74043164295,73005982665,5699227880,7141130110,-6449088760,1566685745,-5114212320,-31310777785,4970869090,23885450220,-96679771205,94200039000,-178103528070,-306274041220,29640895960,-116717122885,188712426220],[-411943375,-11997838840,14898137405,15071190570,-72488337210,91532378715,0,0,0,6405793795,5336370255,-5245358475,9166506240,-60174467685,76249867830,51547100400,-251662562520,304223970270,108385535915,-588223910075,801825676590,16028748520,18205627890,-59649711395,47645853180,-206513435755,161247768360,33064775075,4295336890,-297382706715,883398974420,-5047388725780,7201143277775,116230717995,-537124613845,665391892800],[61894310740,-314129624385,443370096570,413657988760,-2257614298270,3070197217870,0,0,0,67648085160,101215735015,-804836781985,248103516915,-1028030232275,854447006565,197984303955,-385754482915,-615953357310,4617920501735,-26878702253825,39085702123130,446204830660,-2375586089155,3179981620320],[392670659775,-1027783181150,-476147983920,335391559255,1971963836575,-8951356955835,0,0,0,20,55,165]],bc := 0,bk := 2,bQ := [715830,10],dQ := 2 ,md := 2}
def c4_6 : P4_6.chk 4 = true := by decide +kernel
def P4 : List PieceF := [P4_0,P4_1,P4_2,P4_3,P4_4,P4_5,P4_6]
def c4 : chkNF 4 P4 = true := chkNF_of (by decide +kernel)
  (by simp only [P4, List.all_cons, List.all_nil, c4_0, c4_1, c4_2, c4_3, c4_4, c4_5, c4_6, Bool.and_true])
def P5_0 : PieceF := { inf := false,bx := ⟨3,4,3,0⟩,L := 2621440,w := 53,d := 2,tab := [[0,0,-1082070,338760,0,0,-1930480,558395,216415,-67755,-572895,153750,-536155,134690,-1351825,355970,359585,-108350,-181830,19035,376665,-226870,-732605,133100,443850,-128250,107525,-74940,4600875,-2008010,-67210,-110660,512830,-146580,303405,-132555,43262310,-18534965,741155,-413945,695965,-217925,379465,-143380,731022975,-313115100,481035,-271955],[357125,-107515,-165195,8170,0,0,-824205,171835,426065,-120975,89505,-71410,332495,-178400,-368980,16920,449640,-119800,247355,-113375,1504340,-653755,9985,-107845,523530,-145835,319810,-123350,6442480,-2715985,293810,-194345,965350,-330765,301405,-99390,36950695,-15347030,270745,-156485],[396720,-96940,328555,-151430,0,0,-80685,-69890,313215,-55775,310935,-123605,638315,-263720,122045,-123595,223140,-18960,253220,-84155,1297740,-518320,228925,-140540,199495,-16920,159210,-36525,3305965,-1296375,209600,-109725],[132650,18915,317835,-113925,0,0,192095,-125730,-51540,85320,144430,-34645,306210,-101055,200550,-106840,-213475,131370,11690,18435,310800,-97915,150085,-69570],[-274775,154960,17055,13135,0,0,149695,-69780,-444035,187880,-119670,54675,-109935,48935,77010,-31180],[-577895,189180,-219165,64260,0,0,-5,5]],bc := 1,bk := 1,bQ := [20,30],dQ := 2,md := 1,an := 65536,m := 5}
def c5_0 : P5_0.chk 5 = true := by decide +kernel
def P5_1 : PieceF := {inf := false,bx := ⟨4,5,3,0⟩,L := 1572864,w := 42,d := 2,tab := [[0,0,269148,-100818,0,0,541717,-207525,-53830,20163,218542,-79122,218488,-80319,494488,-185394,-102588,35199,167055,-57978,167366,-60810,445238,-162690,-154261,50223,113918,-36978,115001,-41973,393828,-139419,-207926,64284,61934,-18204,61734,-24291,340525,-115878,-261981,75906,8668,-408,8558,-8745,285360,-92241],[-102690,35181,167185,-59484,0,0,445236,-162810,-154476,50175,114307,-38919,114399,-40392,393823,-139683,-208294,64209,61567,-19920,61113,-22734,340519,-116319,-262457,75750,8307,-2439,7844,-7188,285506,-92994,-313533,82053,-45072,12843,-43719,4725,229225,-70176],[-208476,64224,60056,-20598,0,0,340381,-116373,-262745,75705,7630,-3963,7357,-5466,285499,-93315,-313836,81864,-45046,10533,-44623,6636,229504,-70905,-356784,78795,-95599,20811,-91837,12567,173625,-50184],[-313946,81807,-44951,8502,0,0,229589,-71142,-356884,78573,-94573,17841,-93274,15069,174054,-50868,-386399,61647,-137476,19281,-132441,11880,117489,-31932],[-386347,61455,-134791,15276,0,0,117898,-32421,-394554,24174,-164363,3201,-160741,-1383,60166,-15411],[-370000,-42774,-169917,-32913,0,0,0,0]],bc := 1,bk := 0,bQ := [4,6],dQ := 2}
def c5_1 : P5_1.chk 5 = true := by decide +kernel
def P5_2 : PieceF := {inf := false,bx := ⟨5,6,3,0⟩,L := 1572864,w := 47,d := 2,tab := [[0,0,205625,-62409,0,0,408713,-127029,-41125,12480,175123,-52386,174570,-53145,386561,-119361,-78517,21678,144358,-42936,152831,-49431,365518,-112614,-116500,29787,112584,-33786,190771,-76587,348304,-108204,-145376,31593,80826,-25641,702187,-341655,339245,-108381,-105117,-3402,51363,-19917,6381229,-3191163,299447,-93828],[-78711,21717,145254,-44595,0,0,364229,-112071,-117896,30351,113684,-35769,129433,-44880,342531,-105552,-154163,35751,80325,-27108,211182,-95220,324736,-101535,-160809,24057,46710,-19638,1223126,-611967,316546,-102993,56048,-102306,16343,-15537,19221143,-9620229,262032,-82179],[-158686,37932,92841,-34839,0,0,317152,-97881,-196414,41658,52330,-24288,118079,-58566,291000,-90549,-213266,31899,10750,-15081,383126,-203538,262718,-83064,-141063,-26244,-29868,-9000,2281002,-1153989,207545,-63372],[-236933,43572,41172,-32112,0,0,253304,-78564,-265244,35148,-21218,-15711,82476,-68751,208802,-64425,-258928,3624,-73769,-8286,289974,-189306,148705,-44385],[-304273,25845,-44456,-25071,0,0,150906,-45711,-318943,-4359,-112389,-16911,-57452,-45717,85051,-25863],[-329382,-50265,-143464,-39279,0,0,-2,3]],bc := 1,bk := 0,bQ := [0,18],dQ := 2}
def c5_2 : P5_2.chk 5 = true := by decide +kernel
def P5_3 : PieceF := {inf := false,bx := ⟨6,7,3,0⟩,L := 524288,w := 47,d := 2,tab := [[0,0,55610,-14235,0,0,111331,-29506,-11121,2846,49517,-12782,48211,-12505,112212,-30591,-21511,5046,45965,-12575,42962,-11912,130439,-39178,-32731,7272,52279,-16777,50003,-16842,254893,-93348,-39549,7114,107824,-42306,146722,-60527,1322150,-551503,-23737,-3355,503084,-213669,1157154,-496102,18201282,-7784809],[-21705,5112,42166,-11282,0,0,112306,-31438,-33148,7387,38117,-11113,36112,-10601,122543,-36718,-45441,9581,40761,-14062,36097,-12842,172611,-59135,-54411,9689,66974,-27432,64030,-27486,415784,-164092,-51728,3952,188335,-81880,240913,-106293,1928220,-808266],[-45633,9615,30976,-10297,0,0,123800,-38303,-58587,11415,30499,-12351,26817,-11215,143138,-47761,-69638,11515,42373,-20186,32415,-16932,212974,-78868,-74078,7536,87630,-42945,68998,-36707,449796,-180214],[-72428,12675,22018,-12044,0,0,136439,-46359,-84734,12008,24415,-16723,16940,-14115,147763,-52896,-92521,7519,39372,-27877,17777,-20068,178058,-67453],[-97830,9732,9531,-15993,0,0,117036,-42112,-105801,2288,7490,-22092,-5110,-17596,81867,-29965],[-109123,-12089,-20271,-21853,0,0,-1,1]],bc := 1,bk := 0,bQ := [-10,10],dQ := 2}
def c5_3 : P5_3.chk 5 = true := by decide +kernel
def P5_4 : PieceF := {inf := false,bx := ⟨7,8,3,0⟩,L := 1572864,w := 49,d := 2,tab := [[0,0,137209,-29910,0,0,266729,-59433,-27436,5979,122483,-26862,120628,-26859,260909,-58704,-52244,10230,111428,-25530,116057,-28806,261629,-60576,-71717,11616,106910,-27060,175976,-55554,276089,-67776,-64595,1914,115291,-33960,647255,-237372,314938,-84333,68257,-56451,149093,-51117,4408339,-1653969,333006,-93357],[-53883,10854,111594,-26406,0,0,261075,-60435,-73402,12198,112811,-30255,132480,-38493,274120,-67197,-73451,5118,125602,-39027,326898,-116469,312195,-83592,10844,-35124,160481,-56877,1767853,-663006,394429,-116859,551040,-248499,241399,-93135,16025847,-6017517,400025,-121794],[-77650,6654,178692,-59985,0,0,308275,-82218,-36607,-17430,218360,-79881,603304,-225354,376336,-110307,199647,-116919,279000,-108873,4113828,-1549530,507246,-162432,1720017,-701199,407931,-165330,59922132,-22487760,463328,-149631],[49294,-60600,570622,-219639,0,0,446262,-139707,310439,-172770,534066,-214443,2142121,-818994,527159,-173913,1280801,-555981,569796,-239454,11615200,-4385244,451827,-150516],[523237,-272001,1154088,-460611,0,0,507298,-171444,1081135,-508944,747573,-325467,2743242,-1076724,335608,-114042],[1271052,-623331,781224,-370224,0,0,-4,3]],bc := 1,bk := 0,bQ := [-58,30],dQ := 2}
def c5_4 : P5_4.chk 5 = true := by decide +kernel
def P5_5 : PieceF := {inf := false,bx := ⟨8,9,3,0⟩,L := 1572864,w := 50,d := 2,tab := [[0,0,116950,-22254,0,0,224746,-43530,-23387,4449,104972,-20091,103216,-20076,219006,-42561,-45996,8100,96178,-19194,102787,-22668,215732,-42276,-60708,8424,93576,-20556,187918,-54123,211907,-41079,-39629,-4020,102793,-25953,894294,-292824,173744,-25446,172746,-81342,146853,-43200,7197135,-2397321,135165,-10656],[-46111,8115,97249,-20229,0,0,215548,-42288,-61756,8718,102437,-24330,129397,-34026,213330,-41859,-51140,-285,117982,-32019,416416,-133053,189535,-31821,84959,-52212,150061,-44970,2783990,-925149,-34917,56736,991413,-362448,265287,-86373,29151107,-9717213,-51801,62667],[-56640,1512,197070,-59274,0,0,199615,-35943,13506,-28503,244089,-77634,871585,-287637,100997,4200,402871,-166389,282947,-92073,7208473,-2401431,-1078090,454839,3177906,-1101654,503833,-170196,120903685,-40299963,-426340,205863],[153985,-83598,811948,-271221,0,0,162749,-15393,593700,-240642,715798,-242763,3655081,-1221963,-35818,63906,2379494,-849288,789833,-274278,22273065,-7408386,-12833,48387],[966396,-379242,1854789,-630045,0,0,160634,-12288,1996946,-742692,1145541,-406557,4827395,-1625331,122442,-13041],[2215121,-847488,1178369,-443856,0,0,-5,3]],bc := 1,bk := 0,bQ := [-30,18],dQ := 2}
def c5_5 : P5_5.chk 5 = true := by decide +kernel
def P5_6 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 257698037760,w := 67,d := 3,tab := [[0,0,0,21474836480,8963629980,2542580880,0,0,0,39354582195,19064315475,8031786255,-4294967296,-1793584995,-508516185,20065307700,6409139955,427704705,18611524995,8489267835,-7216980,43597774980,-951838200,23715736320,-9221914290,-3679346490,-499470960,22798985160,-14646417630,17763207855,18048642030,-869687625,5480513190,105362018370,-302345563035,380158758900,-12366852285,-17811765885,15813003555,64827568410,-234909388185,285987713460,41326775790,-67200414585,-8599053930,844083997545,-4143806591520,5306250948600,9483166500,-171305691330,227877834045,472022843880,-2473463547840,3341248599150,200981810460,569782519380,-3197955255045,11529777544515,-61536388115325,81463643765520,255851457420,-1635280240335,2389228894185,5009416277520,-29302183549125,43028783489490,210126751635,51451466103900,-154446073796745,278160736570515,-1663447581449715,2487726844693755],[-9385298850,-3181694550,-770803425,16520625030,9696689595,-6396683760,0,0,0,43349524845,12757894290,-7168544220,-15477116190,-1353467040,-6065598270,15437886960,21553654650,-44455283520,20430252555,-25334381175,49677303570,76248052875,-98364772080,84578025870,-17227348530,-18468821070,8326331760,36508141200,-18981318285,-99160696950,105134123565,-513900441285,827953250955,437025970500,-1859420192415,2309513585475,23909271645,-248517218280,305696790750,248582314830,-899937861210,699980759655,796095749160,-4508037223455,7266663776610,3849934886850,-20667897504075,28520776581390,332030474130,-1936820842905,2760003286875,1814827830480,-9028357876215,11114952125700,6119037641130,-34817949662700,57021481096275,39034981109790,-230069905094790,340467069414300],[-20342590110,-1219059135,-16117440330,26908030620,-16107930465,-4366894560,0,0,0,66149985045,214123845900,-560003312145,-1356637965,-96368673015,66575755650,66539747190,62993446770,-487824437505,248521510455,-1206591784725,1861028451795,188217603255,509300440125,-1903074251955,173961695295,-946188429420,1109236330065,310969693710,-107307412635,-1957254924675,1997443382445,-11610074373090,19520284677645,2202836137110,-8152792760940,7654895968455,1130056875060,-5989962878250,8321272303155,948667592025,353949746295,-8828513599470,14158628427315,-89702193684255,175554710949930,17554881390780,-96269464417455,134065708940235],[146230835040,-746918071830,716961211020,756758571360,-3098112779910,3403216981665,0,0,0,542930420100,2179671925575,-7957875357270,979876195785,-4758812257020,5441983179660,2550896567460,-9258277776810,6167261593335,6380596199085,-33886773474165,48600275784525,5302788963285,-12787913264685,599751538365,4730857450530,-24088428927615,30192110135880,2429848519755,6634521461280,-40278391868730,50304156810135,-292611334285080,434184777735540,42144510465600,-230126507358345,317114122195290],[4759925311545,-23866084696245,28957345453650,22106815029210,-112442638224270,141047780691975,0,0,0,24717486156840,-59369814552450,-36629817597525,18882792319875,-98927044490475,127417500328545,11437635081735,12566092171155,-138555832609425,236188083222810,-1387330517666700,2039980801109340,148196660728635,-844732688475705,1205085194210205],[31428370860225,-157089260697525,189143305171380,22121924312610,-56747586428685,-27191723215200,0,0,0,150,450,1335]],bc := 0,bk := 2,bQ := [8589990,90],dQ := 2 ,md := 2}
def c5_6 : P5_6.chk 5 = true := by decide +kernel
def P5 : List PieceF := [P5_0,P5_1,P5_2,P5_3,P5_4,P5_5,P5_6]
def c5 : chkNF 5 P5 = true := chkNF_of (by decide +kernel)
  (by simp only [P5, List.all_cons, List.all_nil, c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, Bool.and_true])
def P6_0 : PieceF := { inf := false,bx := ⟨7,9,7,0⟩,L := 14155776,w := 56,d := 2,tab := [[0,0,-5080320,1537893,0,0,-10887858,3337821,846747,-256338,-3607254,1077867,-3786426,1137213,-8950041,2739474,1191456,-307800,-2518236,782244,-2868723,896778,-7830351,2544615,1237761,-243621,-1950615,722952,-2581632,951048,-9883620,3965490,945837,-44415,-2519694,1211004,-4581927,2139696,-31703130,15374259,176364,357318,-6608817,3432429,-20460195,10162854,-239703975,119411766,-838620,834624,-7208163,3804084,-20073528,10017405,-119950794,59646321],[1179792,-304857,-2651778,810621,0,0,-7287435,2237247,1232199,-247644,-1860354,625725,-2023488,676080,-6186834,1995192,1002618,-85293,-1494801,622431,-1831680,728487,-6335847,2357262,465723,192537,-1758969,899559,-2456649,1155573,-10276659,4584411,-414639,600966,-3033396,1639548,-5036148,2510865,-26801658,13017024,-1508409,1070685,-3804354,2074518,-6148143,3081726,-21957939,10740546],[1007910,-91476,-1498824,583902,0,0,-5061123,1688580,515646,159894,-1330668,635472,-1470231,673164,-4597749,1687068,-241218,502551,-1569024,852417,-1848393,927585,-5176143,2171475,-1241838,923940,-2228148,1238085,-2717388,1384938,-7182837,3331530,-2377647,1368414,-2815479,1545669,-3391281,1703187,-6527547,3127356],[-209682,483273,-1442880,750951,0,0,-3693843,1419660,-1142775,867915,-1710342,938412,-1804788,953073,-3328290,1393578,-2222289,1282257,-2191401,1193130,-2344248,1204470,-3285468,1495989,-3320649,1663497,-2626722,1387719,-2801466,1377675,-2797524,1342899],[-2177172,1256877,-2049408,1086831,0,0,-2487564,1093581,-3239190,1617678,-2403918,1238787,-2446632,1227663,-1987065,932148,-4144041,1862352,-2647485,1301751,-2704320,1265274,-1461240,725544],[-4113531,1844640,-2595780,1241001,0,0,-1293894,639360,-4652505,1870776,-2587707,1142505,-2600937,1116693,-697275,362394],[-4699701,1615464,-2259090,815778,0,0,-27,27]],bc := 1,bk := 1,bQ := [-54,270],dQ := 2,md := 1,an := 262144,m := 6}
def c6_0 : P6_0.chk 6 = true := by decide +kernel
def P6_1 : PieceF := {inf := false,bx := ⟨9,11,7,0⟩,L := 3670016,w := 49,d := 2,tab := [[0,0,594903,-237776,0,0,1199465,-493458,-99151,39627,500919,-194649,501267,-197239,1110607,-449015,-186298,68208,407281,-153419,408282,-159103,1019425,-404082,-276805,96299,313465,-113771,314199,-122367,925960,-358778,-368585,122108,225185,-79534,219699,-87773,831746,-314209,-455679,141267,170482,-69153,127143,-57239,742189,-273959,-512310,136689,322548,-192871,43427,-35644,680268,-252623],[-186499,68201,407526,-156261,0,0,1019235,-404152,-277403,96383,312469,-116214,312971,-119245,925141,-358680,-370390,122766,218216,-78638,217794,-84266,828867,-313075,-462273,144746,134794,-50477,123156,-52472,732069,-268576,-544611,156226,99574,-55734,31922,-26222,639856,-228585,-580284,132734,587200,-396550,-48311,-10962,578712,-209601],[-370864,122906,217063,-81095,0,0,828172,-312872,-464337,145698,123850,-47110,122310,-49266,729096,-267211,-553521,161294,36363,-19691,28854,-21658,628870,-222523,-629497,163100,-32294,-7609,-60023,-1036,529544,-180299,-679153,141680,-22254,-48286,-137918,7707,434303,-142450],[-554828,161924,29383,-18879,0,0,627373,-221865,-634759,165984,-58585,4760,-61788,3157,524755,-177968,-697902,152740,-135246,16926,-144571,14896,422742,-136752,-735302,114982,-185371,7266,-212562,11172,320247,-97818],[-700335,154028,-145590,19173,0,0,420802,-135891,-742920,119203,-216799,21763,-217696,18018,314431,-94955,-752392,53081,-267721,4823,-268732,-4060,205603,-55636],[-755010,54404,-273208,3080,0,0,204526,-55419,-721017,-52689,-302368,-37205,-297899,-45227,105353,-27377],[-624431,-216496,-291206,-120078,0,0,-2,7]],bc := 1,bk := 0,bQ := [6,28],dQ := 2}
def c6_1 : P6_1.chk 6 = true := by decide +kernel
def P6_2 : PieceF := {inf := false,bx := ⟨11,13,7,0⟩,L := 3670016,w := 56,d := 2,tab := [[0,0,463113,-152978,0,0,924960,-315966,-77183,25494,408211,-133707,403661,-133315,895415,-306880,-146255,44254,359289,-118776,349445,-117915,897349,-315336,-217721,62181,327485,-114275,315154,-114856,1044961,-402892,-289054,77609,364121,-148057,390045,-172501,2075236,-966455,-326244,71225,737977,-365176,1221030,-639632,10910375,-5733343,-204601,-24675,3487994,-1863848,9611822,-5180224,151751881,-81580506],[-148184,45241,348973,-115570,0,0,863600,-297325,-220991,63714,298006,-101115,292237,-100415,851064,-298858,-296328,80955,258945,-94584,246427,-93086,904512,-336728,-371365,94927,257622,-110215,244342,-111671,1220252,-516726,-423494,92330,386026,-197967,434908,-236936,2856788,-1408659,-405737,46984,1057103,-580573,1680606,-933800,14068086,-7454475],[-298363,81907,237626,-85904,0,0,819658,-291256,-377382,97727,191276,-77777,183059,-76223,821058,-302330,-453470,107891,166588,-83720,147493,-79765,910765,-362089,-513760,104300,197214,-122444,169620,-118132,1280292,-573286,-537394,74242,378430,-245532,381651,-263137,2701938,-1343937],[-459461,110964,127391,-66024,0,0,772835,-288218,-533957,114765,85928,-66682,73103,-63287,763231,-296450,-594110,104013,71175,-85834,39368,-76587,821701,-343035,-627162,69636,106136,-136787,49041,-119693,1041332,-477330],[-604648,109445,15284,-60067,0,0,675408,-265027,-657278,85246,-24409,-72324,-43127,-66689,614735,-250712,-679222,32165,-41672,-104209,-85635,-90790,564852,-245112],[-692441,38920,-99799,-78694,0,0,465451,-192619,-682234,-49049,-136448,-112448,-158019,-106610,295362,-127260],[-610934,-194649,-200291,-154203,0,0,-4,7]],bc := 1,bk := 0,bQ := [-30,28],dQ := 2}
def c6_2 : P6_2.chk 6 = true := by decide +kernel
def P6_3 : PieceF := {inf := false,bx := ⟨13,15,7,0⟩,L := 3670016,w := 58,d := 2,tab := [[0,0,375878,-105357,0,0,744718,-216615,-62648,17556,341159,-96089,334287,-94605,746058,-221543,-124652,33299,318988,-93408,302277,-89355,818858,-260155,-179184,43624,340520,-111979,317889,-107569,1253666,-467992,-219064,45038,539840,-214473,607590,-255115,4123892,-1812195,-178440,6300,1685889,-759731,2987939,-1379672,30994439,-14352933,303618,-241619,10206910,-4746581,28658945,-13371855,508916422,-237346102],[-120625,31157,301846,-87423,0,0,749038,-227731,-181970,44653,281125,-86597,270350,-83622,801722,-257509,-240572,54712,295166,-103068,269032,-95396,1032310,-370643,-285473,55720,416836,-171010,386809,-164521,2026321,-839643,-276472,28224,925823,-420889,1061941,-495397,7189348,-3246999,-69337,-95907,3178604,-1483314,5048889,-2368177,43917885,-20264461],[-244539,56441,249257,-84077,0,0,826169,-274785,-305084,64610,256103,-98973,237096,-92617,948791,-338366,-352892,63399,331946,-147791,282497,-130354,1353734,-533778,-363177,40208,589243,-283241,507242,-254499,2717110,-1173522,-274528,-35000,1381797,-669508,1366769,-676312,7913968,-3568677],[-366556,69622,231318,-103957,0,0,964548,-353164,-415120,64050,273388,-140070,236858,-126231,1111821,-429947,-434967,38948,408750,-222810,306734,-182616,1513036,-624750,-396356,-21819,730642,-395801,515566,-308784,2459339,-1065253],[-463561,52038,239247,-148071,0,0,1047540,-410102,-485682,19103,297264,-200690,231755,-174496,1078893,-435827,-462493,-47306,421949,-290647,250292,-221529,1140124,-474866],[-503877,-28490,216873,-201936,0,0,832302,-336175,-470768,-118657,227398,-252133,139260,-217840,553656,-225659],[-396456,-257621,60411,-247933,0,0,-6,7]],bc := 1,bk := 0,bQ := [20,42],dQ := 2}
def c6_3 : P6_3.chk 6 = true := by decide +kernel
def P6_4 : PieceF := {inf := false,bx := ⟨15,17,7,0⟩,L := 3670016,w := 58,d := 2,tab := [[0,0,308963,-73871,0,0,591806,-144242,-51486,12306,275784,-64911,270099,-64071,565839,-135002,-103074,23513,241273,-55300,227366,-52864,503916,-105546,-158971,35385,202841,-42252,165786,-31444,136621,87059,-216427,47047,154957,-15176,-12605,59129,-3043609,1748677,-245110,47565,284700,-10458,-517357,435225,-42049709,21833630,221250,-157199,10769193,-4311223,31451190,-12687724,664625915,-270873827],[-103543,23611,235380,-55111,0,0,544583,-128163,-160504,35679,199634,-45773,191717,-44401,510167,-112749,-222172,48258,165508,-36113,142194,-30548,410218,-56133,-285407,60046,151395,-30128,85164,-7413,13975,190981,-327354,62076,333039,-89817,189060,-22911,-744971,927591,-150262,-28322,3044145,-1195936,5083320,-2020886,54303707,-21636804],[-223466,48545,154847,-35672,0,0,498302,-109515,-291721,61712,121308,-27965,107713,-24871,470990,-93065,-362224,73612,109942,-27440,67146,-15351,442988,-55713,-418737,77252,221824,-72625,118937,-38220,838044,-135219,-372202,34580,1140582,-451010,1133225,-459879,8715482,-3326064],[-367348,75131,73441,-19236,0,0,481235,-100688,-446101,86618,56250,-20223,29790,-13020,503079,-103999,-515571,90013,111598,-50155,26146,-23919,715125,-172417,-532123,65198,468015,-206108,250754,-133133,2241817,-787605],[-533329,96278,653,-14175,0,0,510386,-115801,-613302,96166,12431,-33852,-42111,-17206,568242,-142464,-660628,72100,146126,-108836,-32173,-49826,851978,-265734],[-701218,87514,-77150,-28105,0,0,463356,-118027,-755204,47348,-55179,-73171,-155204,-40866,362885,-100338],[-780356,-36337,-201893,-85218,0,0,-8,7]],bc := 1,bk := 0,bQ := [-94,70],dQ := 2}
def c6_4 : P6_4.chk 6 = true := by decide +kernel
def P6_5 : PieceF := {inf := false,bx := ⟨17,19,7,0⟩,L := 3670016,w := 59,d := 2,tab := [[0,0,267145,-56686,0,0,509426,-110824,-44164,9296,245603,-52514,242130,-52430,503948,-110978,-85243,16506,231754,-51576,239800,-57169,514411,-117180,-111716,17157,234606,-57267,359366,-107604,564907,-138327,-82869,-3962,273731,-76888,1236620,-438158,718978,-197848,197722,-119609,396542,-128051,7819573,-2872051,1101403,-341747,1866029,-748860,715222,-252294,68767404,-25336738,1276571,-409563],[-85621,16604,231828,-52990,0,0,512215,-116466,-114509,18088,242374,-61754,275591,-75446,552366,-133924,-103878,3605,286880,-83657,619099,-209307,667900,-179410,64021,-70623,400569,-131845,2938648,-1072428,980055,-297640,1010848,-434203,676726,-240919,22385598,-8247281,1743942,-582652,7112858,-2700285,1351639,-498302,255112701,-94001250,1822512,-615601],[-112851,6853,366860,-114849,0,0,646277,-171570,-23356,-38570,497696,-169694,1055773,-377132,854339,-251622,399464,-209202,723804,-260771,5651631,-2080456,1357202,-440706,2588808,-1033928,1201758,-446173,51549359,-19002480,2570140,-891912,19254176,-7196525,2345074,-878906,961325865,-354198712,2339769,-812007],[188725,-131642,1277342,-466928,0,0,1139090,-360528,802727,-376096,1517961,-565404,4694288,-1738023,1653201,-554526,2963499,-1195061,2003372,-756413,23976736,-8857387,2521989,-879928,12753048,-4831400,3028999,-1150016,178768266,-65905420,2403191,-842408],[1561882,-678797,3799791,-1421217,0,0,2051069,-706692,3463909,-1409373,3535521,-1340206,11420592,-4248335,2530073,-889742,9041434,-3504291,3960414,-1519203,41835809,-15478743,2292659,-810145],[4855008,-1962051,6576296,-2485490,0,0,2479499,-879046,8137280,-3226447,5074981,-1966440,11971646,-4500636,1737082,-617099],[9827973,-3941203,5659394,-2247448,0,0,-10,7]],bc := 1,bk := 0,bQ := [-4322,1820],dQ := 2}
def c6_5 : P6_5.chk 6 = true := by decide +kernel
def P6_6 : PieceF := {inf := false,bx := ⟨19,22,7,0⟩,L := 3670016,w := 60,d := 2,tab := [[0,0,225335,-41265,0,0,423497,-79121,-37551,6874,203307,-36876,198770,-36365,410916,-76580,-76006,13279,180101,-32396,179113,-34139,400937,-74977,-118870,20251,155470,-27783,265426,-66199,407347,-78708,-164770,27132,131104,-23639,1952332,-608125,507239,-112266,-198733,28875,113551,-22134,36339731,-11553829,1078893,-295505,-97185,-14077,97166,-21588,1295836267,-412273561,820240,-215523],[-76251,13328,175088,-31885,0,0,397555,-73976,-119594,20412,149239,-27076,151673,-28994,386120,-72128,-167356,27832,121395,-22071,184106,-44569,384499,-73563,-213050,33229,93125,-17479,732452,-224910,422248,-87682,-196149,16947,70796,-15491,6896089,-2187836,581265,-140413,403114,-186060,61016,-18361,95673853,-30269841,507380,-119539],[-168804,28252,121174,-23359,0,0,372530,-69860,-223628,36484,87760,-17416,122908,-30030,364656,-69636,-280467,43568,52250,-11606,315165,-98329,374071,-75173,-294618,34489,19676,-7868,1775992,-569499,417555,-91833,-49627,-59941,-7025,-7609,12931361,-4084143,376384,-82145],[-287407,45640,68738,-18627,0,0,348854,-67319,-356132,53802,15824,-8855,123113,-44772,340317,-67725,-407649,52759,-35977,-1288,504641,-176484,338559,-70840,-359144,14595,-89798,4011,2308777,-753515,295089,-61579],[-444510,64351,3047,-16065,0,0,312558,-62839,-530976,68460,-95188,2590,66313,-50904,281879,-57981,-588435,54068,-191048,14980,325372,-152054,221277,-45129],[-661053,76706,-150728,-1288,0,0,220765,-45353,-786907,66780,-305494,17640,-211178,-15638,131279,-26530],[-950285,35917,-434536,84,0,0,-12,7]],bc := 1,bk := 0,bQ := [-58,42],dQ := 2}
def c6_6 : P6_6.chk 6 = true := by decide +kernel
def P6_7 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 360777252864,w := 71,d := 3,tab := [[0,0,0,25769803776,11240770590,2773002162,0,0,0,48711151314,6811224441,34527537849,-4294967296,-1874463927,-462167034,24323058984,10530545004,-3674840673,23475179805,8971269846,667028103,61194898212,-60694688250,117718918863,-9173679606,-3695510133,-290821503,25855445910,-482872257,-4436466132,25949411817,-18722972856,32245417344,135533293266,-463709086848,662023966359,-13594324086,-9694864578,5313461181,51422300454,-120044858115,112346370801,67620773913,-259789166427,359287528950,608347810182,-3121985917869,4417887943623,-7485115638,-66078288297,70589673042,242353003746,-1071142844877,1260640000494,368129068881,-1891905006096,2561061451872,3800982175662,-21573460676523,31147539134922,81459489279,-528519453462,631071571137,1511410570131,-7731206351862,9893191767228,2005899312102,-9223154189424,9911434730547,26921680186569,-157648512828975,231472934708673,749158388748,-3946688005764,4921432708794,10062292761633,-54050585907906,72086453709795,1826364894501,77720108183571,-249049645160463,219993326452473,-1310417669534169,1952419565953185],[-9259280100,-3571908186,-124533948,22800181677,7595659050,-10124158065,0,0,0,101995172097,-266263831554,371680048929,-14859901959,-4539393243,866532786,29332415931,-12152391762,-21488079564,32200297395,-45579250416,44300523960,288019283853,-1227837463734,1624000004739,-17833700955,-17376603573,17955149394,95899788159,-284557883484,215265270171,137371858092,-615686022504,822387071877,1424473335789,-7467844417530,10263097684749,11263997871,-178052390649,216871400928,612325956774,-2772207059349,3131087985564,995923550286,-5470161036942,7785230829264,9726093804630,-55038223084635,78636523506702,285491396841,-1540383506907,1905445560438,4301723216448,-21862559557440,27470210632137,7649626278504,-43912063967688,63651210472038,78004301555334,-455890157864253,667127197703211,2362080351918,-12138197900934,15315756882258,32309580441348,-171679834728087,225394630775958,66019599705948,-384805228139619,561814938873783,798516677548359,-4765108296255573,7110706093519413],[-21655172889,1007849178,-2651757003,47336501625,-53460039045,-45730892907,0,0,0,697791637746,-3168027901752,3920512764903,-24445746759,508078893,5859168147,145894937685,-270807305328,-153323421384,203847568512,-758503473735,795720488178,2621254891962,-12909928884426,16360068807117,32245223304,-241179446802,310140964056,1088710586334,-4250544923688,3696830885811,1695776562858,-8918623150521,12369723919140,18650042804484,-102208975795311,141343686169224,575509367811,-2728248589080,3289908905808,8801088391221,-41694572348457,47499181021404,14430848027001,-82160756891325,119074612103118,179267300126544,-1034612349922872,1493679282058068,5063508473520,-24690021057471,29932947725184,80009208347880,-399463380464442,481285861582344,148600024841667,-878637731129403,1303254361832871,2894575358816064,-17301018592391436,25855813783715874],[-34303011750,86304389892,-64718187492,150117676506,491476990074,-1966627010691,0,0,0,3184237054425,-10893391461666,7086442461315,-15060647910,221846426928,-169189290333,575405010894,1579611103182,-7625097717300,1144846267236,-3517658128845,2937507607041,12047437061667,-45490113716544,36652537624815,338424592863,-359138119515,-32873258565,5161380938343,-7611861266268,-18431860828794,8870894935413,-42295121924727,56000946670200,82128665301543,-342793309050402,296362436437515,3278501955540,-8851283619675,2882293315209,42960514300809,-115472022898197,-32278445727192,70490837242329,-391683803712033,554684936622054,860487611402181,-5017911319393035,7316465002162554],[-27520090521,742683250197,138721362129,1028503690452,2520105260190,-8855453876073,0,0,0,15938478759378,-48881183249367,11965974883884,146366016069,1857795896208,894418666617,4547864797644,4810778972244,-36220789776339,5307078798735,-15175633432554,34795930105356,56241284206821,-222052590648882,170544858813378,1715188235061,6165176962077,-12624485076273,27050296000560,-4436095229874,-209411013957600,22103408088426,-47298514325664,-18171691861785,324945120795204,-1725743995676862,2263071064926714],[164035198362,4974154396260,10749416690040,4846188439029,16951618357779,-919976099091,0,0,0,48428951107383,-81173674870197,-176365745954895,1153729514091,19658081598435,13773519963126,22462571793585,53862273917172,-314489500533243,9413998179390,71379058295475,-220859451604827,152412291619728,-398098346555973,-165611737055730],[1926282416646,72857048167512,-133201420724442,30338072122701,40814263736589,-337439746838901,0,0,0,147,441,1344]],bc := 0,bk := 2,bQ := [12025944,84],dQ := 2 ,md := 2}
def c6_7 : P6_7.chk 6 = true := by decide +kernel
def P6 : List PieceF := [P6_0,P6_1,P6_2,P6_3,P6_4,P6_5,P6_6,P6_7]
def c6 : chkNF 6 P6 = true := chkNF_of (by decide +kernel)
  (by simp only [P6, List.all_cons, List.all_nil, c6_0, c6_1, c6_2, c6_3, c6_4, c6_5, c6_6, c6_7, Bool.and_true])
def P7_0 : PieceF := { inf := false,bx := ⟨4,5,4,0⟩,L := 18350080,w := 56,d := 2,tab := [[0,0,-6370315,1964900,0,0,-13989290,4378710,910105,-280735,-4542440,1357090,-4770780,1436540,-11506215,3548580,1488130,-427910,-3024280,883295,-3484810,1042090,-9666335,3036355,1767780,-456330,-1939140,608300,-2721355,890715,-9939615,3610320,1761830,-369355,-1786715,788585,-3641575,1575700,-21061145,9746170,1330805,-95620,-4726190,2516780,-14427105,7166005,-110050850,55233080,-1015,604205,-22004255,11350955,-72311015,36217160,-1013618305,506733150,-869435,1052030,-18601135,9924915,-68203345,34271510,-503249495,251564810],[1473465,-423430,-3223325,940345,0,0,-9312100,2829225,1752730,-455595,-1953455,560280,-2204195,647255,-7627375,2348045,1790075,-396585,-1064035,346465,-1607655,538370,-7040040,2404150,1574195,-241115,-718690,383425,-1779855,788445,-9720095,4090485,1081920,23415,-1291605,868665,-4080475,2072595,-24699640,11912530,317905,399665,-3526845,2198000,-12481980,6349070,-88094860,43796060,168665,469455,732655,459900,-14717255,7518000,-72425430,36166025],[1786995,-398895,-1187095,359100,0,0,-6034210,1865640,1594390,-260680,-477260,198135,-780045,305585,-5106010,1694630,1189195,-48510,-47670,155120,-827085,446495,-5392345,2105635,623140,213500,293860,150150,-1582630,906290,-8240295,3765055,99890,433020,1633030,-295505,-3423455,1868265,-15815345,7754005,695905,120330,11631690,-4654790,-4225725,2285500,-14055405,7086800],[1193150,-56000,-211050,176085,0,0,-3861410,1316175,620200,200165,218645,94395,-292075,290955,-3286325,1247365,-30975,463470,912975,-121380,-711900,537810,-3442915,1514450,-470330,601125,3729950,-1302350,-1400105,881370,-4100040,2007460,668570,-1715,25182325,-10809960,-1730295,1018640,-2507015,1389640],[-94360,484715,59360,203245,0,0,-2212700,883505,-850920,755300,553210,30345,-358085,401380,-1702260,770455,-1430625,909790,2003820,-597275,-887005,617050,-1385055,723905,-1245020,680155,7886340,-3235400,-1257130,719985,-597205,420805],[-1690395,1018815,-74935,275835,0,0,-973875,500780,-2357145,1162840,561855,-39025,-714140,491610,-589925,370090,-2542435,1043595,2387210,-923580,-1179360,587335,-214340,210910],[-2998625,1241485,-456575,295610,0,0,-298830,236775,-3196130,1067710,182245,-113575,-1048320,395710,-113575,122885],[-3219335,749980,-680540,51065,0,0,-35,35]],bc := 1,bk := 1,bQ := [-350,490],dQ := 2,md := 1,an := 262144,m := 7}
def c7_0 : P7_0.chk 7 = true := by decide +kernel
def P7_1 : PieceF := {inf := false,bx := ⟨5,6,4,0⟩,L := 2097152,w := 50,d := 2,tab := [[0,0,322557,-135652,0,0,653042,-284168,-46080,19376,277997,-114004,279114,-115880,610857,-261972,-86287,33452,233574,-93112,238730,-98936,568541,-240084,-127154,46920,188382,-72344,212953,-92532,527558,-219496,-168563,59596,142332,-51648,296887,-160092,493708,-204096,-209260,70480,97163,-32364,1430232,-927792,488650,-208264,-246260,77376,55564,-16544,16881603,-11238780,575725,-273220,-280415,80588,10220,704,9184793,-6119236,436053,-189652],[-85932,33136,235039,-95356,0,0,567653,-239572,-127003,46684,190085,-74916,193365,-78372,523777,-217156,-168585,59396,144367,-54684,157628,-66240,479822,-195160,-209654,70424,98461,-35124,149008,-73104,437241,-174596,-248017,78132,55148,-18416,277424,-171632,399017,-157476,-276395,77404,8859,-636,1110567,-731676,366288,-144384,-305862,75272,-37367,15708,908457,-609412,303828,-112576],[-168698,59400,147421,-58180,0,0,478249,-194212,-210335,70716,101329,-38724,107706,-44456,432219,-171484,-250502,79480,57194,-21672,76055,-37228,386069,-149284,-286845,83876,13607,-6156,67668,-46464,339959,-127772,-316258,81528,-29882,7976,120111,-95948,292671,-106140,-341077,73572,-74384,21296,84404,-89616,239634,-81656],[-251008,79728,60999,-25852,0,0,384451,-148332,-288663,84876,16383,-9868,23405,-16132,336363,-125676,-320944,84272,-26606,3624,-7842,-12152,287830,-103496,-346019,76300,-67673,14196,-28909,-16588,238263,-81468,-362877,59780,-105896,20944,-60432,-16352,188501,-60468],[-321755,84700,-22272,-1104,0,0,287122,-103192,-347906,77304,-63654,9384,-56852,3056,238064,-81728,-364796,60640,-100566,14904,-85501,1028,189360,-61584,-369684,32256,-130945,13700,-109147,-7076,143030,-44408],[-365351,60876,-95046,9096,0,0,191448,-63280,-370198,32312,-124882,7176,-118453,772,144547,-45820,-358472,-11824,-145376,-3840,-132105,-17308,97640,-29712],[-358460,-11984,-138698,-10792,0,0,98392,-30416,-324370,-76712,-146277,-34268,-139230,-41496,50666,-15368],[-260561,-168204,-130160,-80672,0,0,-1,4]],bc := 1,bk := 0,bQ := [6,40],dQ := 2}
def c7_1 : P7_1.chk 7 = true := by decide +kernel
def P7_2 : PieceF := {inf := false,bx := ⟨6,7,4,0⟩,L := 1048576,w := 52,d := 2,tab := [[0,0,126457,-44426,0,0,251195,-91374,-18065,6346,112830,-39176,113303,-39950,241865,-87746,-34942,11560,99430,-34276,107714,-40080,235251,-85786,-50870,15752,86419,-29838,153185,-69682,238073,-89334,-66095,19054,74571,-26326,620908,-340780,276524,-113316,-77203,19434,66244,-25116,5566256,-3169892,458219,-218898,-75420,11816,65662,-28620,78134028,-44633340,1148360,-611296,-69865,1210,51806,-24980,45353286,-25904964,677212,-344436],[-34051,10986,100099,-35230,0,0,232226,-84096,-50608,15532,86519,-30538,92397,-34466,224079,-81430,-66707,19306,72857,-26078,107592,-47112,220187,-81334,-80492,21176,59642,-22192,237568,-125524,227767,-87918,-83808,16388,47827,-19466,1018041,-574094,264136,-110944,-54536,-7676,37620,-18044,5594788,-3167276,345997,-159118,-40863,-24002,21200,-13628,5713891,-3251970,272414,-119948],[-67241,19578,76699,-28922,0,0,213696,-77680,-83619,22882,60935,-23678,77374,-33696,205039,-75090,-98112,24404,45297,-18898,113499,-59066,199765,-74610,-106515,21614,29792,-14640,271974,-153976,199734,-77276,-102351,10706,14227,-10910,798012,-453628,200408,-80324,-101808,516,-4272,-6272,910419,-521998,168242,-65312],[-100515,25730,53633,-24402,0,0,191417,-69930,-116066,26940,32749,-17230,57673,-32122,178690,-65520,-128225,25158,13107,-11366,86810,-54492,165779,-61262,-135287,19178,-6054,-6556,158660,-100824,149111,-55118,-142042,11304,-25918,-2384,168841,-113814,122062,-43628],[-132745,27662,23622,-18228,0,0,159589,-57858,-146919,25602,-2157,-9862,19472,-22868,139728,-50112,-157624,19848,-24283,-4634,19354,-30744,116796,-41044,-165384,10156,-44409,-1934,6731,-33306,89423,-30110],[-161864,22156,-16122,-10304,0,0,114721,-40010,-171964,13680,-40604,-5424,-29398,-12720,88342,-29744,-175517,-1534,-59272,-5676,-43498,-16908,59798,-19068],[-177586,-468,-54394,-9792,0,0,59842,-19216,-171050,-25588,-68186,-15648,-63354,-19800,30277,-9110],[-145952,-66920,-66205,-35698,0,0,-1,2]],bc := 1,bk := 0,bQ := [-4,8],dQ := 2}
def c7_2 : P7_2.chk 7 = true := by decide +kernel
def P7_3 : PieceF := {inf := false,bx := ⟨7,8,4,0⟩,L := 2097152,w := 54,d := 2,tab := [[0,0,205011,-61348,0,0,397178,-122392,-29282,8760,185312,-54976,182480,-54416,382844,-117424,-54245,14652,167847,-50036,161094,-48504,369285,-113004,-66388,13408,157204,-48848,144716,-45600,358045,-109916,7534,-31688,172121,-60828,155262,-56744,353970,-110600,800685,-437356,298143,-128788,336784,-154064,373466,-123272,10547372,-5320816,1038941,-504508,1967204,-976592,479908,-179568,238235486,-119175224,6640066,-3309688,22125736,-11063664,936334,-409736],[-57867,16484,162624,-48384,0,0,368195,-112516,-81947,21140,144786,-43736,140941,-42812,354113,-108076,-97238,20584,132164,-42112,122903,-39652,341641,-104652,-64545,-4948,135545,-48972,120282,-44904,333419,-103588,227409,-161260,190341,-82076,185683,-84996,336232,-108304,2357956,-1237920,434590,-210264,617405,-309100,368662,-128072,23876467,-12006404,1512286,-751912,3723080,-1870224,482626,-188504],[-107465,25660,122274,-38312,0,0,339204,-103504,-125804,25584,107559,-36308,102314,-34872,325190,-99640,-115326,9880,103085,-40044,91301,-36764,313400,-97184,4252,-61776,124399,-57380,109654,-54360,306412,-97472,617904,-381360,213185,-109020,233922,-125864,309080,-102944,4052169,-2100012,494509,-256028,811954,-422744,328284,-116864],[-147971,26132,84749,-32268,0,0,308991,-95076,-151899,16036,73813,-33788,67130,-31896,293471,-91236,-104333,-21636,76357,-43020,62846,-39512,279187,-88468,102197,-140460,104778,-66200,92581,-65628,266392,-86960,870218,-537384,185325,-116188,216436,-139760,253271,-85796],[-171725,11852,48578,-30920,0,0,273218,-85624,-162089,-9524,37803,-35188,30228,-33248,251903,-80084,-90989,-64516,37935,-46580,24096,-43904,227821,-73884,118672,-190928,53393,-67724,40393,-68492,197251,-65284],[-185300,-18064,6688,-33456,0,0,222203,-71300,-171377,-49572,-9296,-40032,-16797,-38740,186764,-60624,-107909,-111364,-18155,-53772,-30924,-53104,142109,-46652],[-194266,-69704,-43456,-44576,0,0,138787,-45316,-170779,-122044,-58835,-61692,-64166,-62376,78980,-25984],[-147599,-188924,-71633,-93092,0,0,-3,4]],bc := 1,bk := 0,bQ := [-74,56],dQ := 2}
def c7_3 : P7_3.chk 7 = true := by decide +kernel
def P7_4 : PieceF := {inf := false,bx := ⟨8,9,4,0⟩,L := 524288,w := 54,d := 2,tab := [[0,0,43454,-11398,0,0,83979,-22804,-6208,1628,40219,-10589,40742,-11002,83854,-23123,-12315,3088,37581,-10097,48567,-15369,88571,-25606,-17503,3990,36383,-10301,144754,-59085,112242,-36482,-19709,3396,38892,-12200,1131278,-498483,219957,-84441,-11790,-1880,51546,-18602,13516821,-6003203,731746,-310171,29173,-22007,88755,-35680,232273941,-103220275,2992593,-1299529,89959,-51205,99908,-41322,146246700,-64983744,1674136,-711631],[-12349,3097,38244,-10597,0,0,84270,-23714,-17831,4122,36335,-10518,44953,-14557,88448,-25989,-21304,4077,35797,-11115,97406,-38929,103049,-32849,-18093,867,38171,-13061,426017,-185931,146299,-52041,11123,-14104,45922,-17362,2651215,-1173751,245583,-93062,140010,-73438,57292,-22800,18437273,-8156858,54133,26043,247101,-123564,67496,-28359,20287630,-8991142,192297,-51136],[-22416,4562,41988,-14114,0,0,91500,-27808,-24864,3848,40492,-14411,72850,-29020,100903,-32429,-21062,113,41522,-15917,204213,-88589,122476,-42265,508,-11792,46158,-19076,758714,-335353,159356,-57929,67427,-44080,53135,-23203,2909269,-1283055,159428,-52837,135602,-77421,58196,-26835,3761896,-1658219,140096,-45121],[-26537,2525,59646,-24277,0,0,104643,-34637,-23283,-1301,53394,-22757,119303,-52247,114858,-39653,-9106,-10361,52136,-23598,290801,-129704,129721,-46443,25028,-28730,53575,-25788,707657,-314100,133867,-47674,62914,-49454,53735,-27795,930017,-412817,117679,-41060],[-21728,-4807,82555,-37488,0,0,114989,-40440,-13220,-11935,65842,-31869,143527,-66488,117693,-42305,4897,-24030,57725,-30401,243761,-112693,114846,-41622,25752,-38369,51317,-30256,294981,-137865,99689,-35949],[-10860,-17138,88086,-44323,0,0,110474,-40204,-2040,-26266,63174,-36224,112946,-58440,99772,-36646,9881,-38343,48078,-33374,118315,-65062,80060,-29518],[-157,-34008,65094,-41516,0,0,81013,-30138,7874,-46919,41042,-36528,57014,-44187,52383,-19842],[18044,-64790,27847,-39851,0,0,-1,1]],bc := 1,bk := 0,bQ := [4,4],dQ := 2}
def c7_4 : P7_4.chk 7 = true := by decide +kernel
def P7_5 : PieceF := {inf := false,bx := ⟨18,21,8,0⟩,L := 67108864,w := 54,d := 2,tab := [[0,0,4587811,-1025964,0,0,8631953,-1978324,-655376,146544,4175916,-923264,4095930,-910888,8361151,-1906572,-1307348,278416,3741949,-817124,3573963,-792524,8074736,-1831008,-2026925,422404,3270346,-702008,3006032,-666032,7767659,-1749836,-2826979,580588,2750999,-574812,2381593,-529268,7435275,-1661468,-3729084,757632,2166300,-429424,1687564,-379744,7071557,-1563780,-4842928,993040,1535671,-275644,897596,-210496,6671655,-1455228,-6061671,1234812,821903,-101068,8460,-25648,6226151,-1332524],[-1311118,279288,3653282,-803960,0,0,8069360,-1830144,-2035139,424252,3172230,-688296,3084119,-676284,7756155,-1748140,-2840000,583328,2643265,-561220,2458469,-538340,7417010,-1659128,-3742167,758988,2056348,-420064,1765134,-388424,7046425,-1561364,-4767817,956228,1383180,-255104,987952,-223824,6636640,-1452304,-6021514,1210072,621938,-68968,90164,-34800,6178513,-1329076,-7356000,1448384,-244918,140808,-912328,163936,5660112,-1187952],[-2844470,584296,2545493,-548932,0,0,7410874,-1658328,-3751382,760776,1948029,-408084,1852523,-398124,7033697,-1560084,-4776811,956428,1273672,-248416,1080826,-234632,6617351,-1451244,-5948928,1174704,546992,-83744,209052,-55232,6154038,-1329752,-7317385,1424420,-297281,107508,-819796,155360,5628511,-1190892,-8894291,1693484,-1286466,328584,-1980182,374504,5023272,-1029600],[-4781463,957180,1182342,-245448,0,0,6611636,-1451184,-5957300,1175424,428064,-75936,316881,-66996,6140087,-1329372,-7314066,1418216,-427043,111468,-678801,131620,5605964,-1191152,-8899658,1687960,-1426652,326032,-1846882,355576,4990263,-1031324,-10744018,1970712,-2613742,571704,-3246993,610660,4268927,-843612],[-7319177,1418708,-558011,121116,0,0,5597878,-1191000,-8905731,1686588,-1575452,333376,-1714280,342768,4972568,-1031680,-10774488,1976176,-2780359,573612,-3081493,586932,4240431,-845900,-12884152,2229152,-4212624,834176,-4686711,834620,3371339,-627100],[-10763422,1969256,-2936615,578908,0,0,4230762,-846584,-12896271,2228268,-4383988,830512,-4540252,830032,3352382,-630936,-15234399,2365500,-6051396,1052576,-6343382,1019112,2330297,-391508],[-15242841,2365252,-6208457,1034420,0,0,2322484,-395680,-17559622,2161704,-7881577,1038644,-7999650,994872,1182394,-167224],[-19079947,1079548,-9033712,359088,0,0,-25,20]],bc := 1,bk := 0,bQ := [-358,312],dQ := 2}
def c7_5 : P7_5.chk 7 = true := by decide +kernel
def P7_6 : PieceF := {inf := false,bx := ⟨21,24,8,0⟩,L := 4194304,w := 61,d := 2,tab := [[0,0,238963,-45880,0,0,445528,-87680,-34135,6552,220442,-42128,215321,-41320,439060,-86880,-68264,12480,203819,-39224,192334,-37360,446657,-90856,-104895,18584,196105,-39528,176409,-36200,524215,-118232,-141254,23792,230336,-54080,207289,-51176,1015260,-283488,-161010,22480,475997,-139400,552271,-171480,4480443,-1439928,-72192,-16256,1975177,-642792,3387316,-1122400,35316580,-11717984,696404,-283104,12911068,-4291296,31393959,-10463064,423186029,-140988104],[-68549,12552,196849,-37928,0,0,438538,-88208,-105981,18888,182001,-36008,174950,-34736,461178,-97360,-145503,25112,183592,-39872,165467,-36216,593383,-143128,-181676,29216,257421,-68168,227113,-62056,1370647,-403928,-184782,21040,694696,-217984,754912,-244032,7163592,-2336000,3994,-52688,3464397,-1145416,5274437,-1757064,70536198,-23455152,1488949,-560392,28117734,-9365232,60433960,-20146240,1419448971,-473014712],[-146730,25488,163583,-34456,0,0,500838,-112368,-188849,31528,174661,-42056,160806,-38768,648750,-163568,-225060,34336,268027,-77560,225743,-66456,1286990,-378160,-220556,21920,689404,-222880,614554,-203024,4561637,-1470216,-41737,-50712,2628370,-874000,2848970,-955088,25773089,-8526376,970854,-403760,13323064,-4437568,18460637,-6156104,216700415,-71869592],[-232069,36616,183037,-50824,0,0,792973,-213768,-264921,36584,291152,-92160,251985,-80808,1283213,-379272,-253222,19504,675423,-226264,536161,-183784,3112146,-989840,-91626,-50480,2017510,-679920,1662395,-568440,10841376,-3557568,594907,-299256,7098133,-2375752,6567450,-2208464,49264026,-16245904],[-289203,31416,367997,-126024,0,0,1570100,-477344,-263948,6688,722710,-251952,596128,-212096,2602265,-823080,-102394,-67760,1722321,-593896,1244103,-440216,5785864,-1880704,426241,-270696,4538807,-1540312,3096432,-1070464,15581425,-5102312],[-215280,-30336,898734,-323184,0,0,2862710,-912752,-28663,-119912,1686036,-598240,1318028,-479264,4090426,-1322256,459484,-320224,3473392,-1208640,2162064,-782080,6714758,-2182768],[208170,-237072,1875529,-684328,0,0,3671411,-1187640,744682,-472016,3026897,-1093864,2210317,-830280,3322229,-1073224],[1391479,-777368,2624121,-1016680,0,0,-13,8]],bc := 1,bk := 0,bQ := [-36,32],dQ := 2}
def c7_6 : P7_6.chk 7 = true := by decide +kernel
def P7_7 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 481036337152,w := 73,d := 3,tab := [[0,0,0,30064771072,13555589831,2902101972,0,0,0,58263510053,-7232743196,63925081633,-4294967296,-1937658163,-414586004,28643579615,14032503044,-7059227126,28073149475,9508806489,3357225039,78829761759,-123411625043,218073984044,-9168103217,-3318898478,-988852179,31108761292,2620292745,-15593089659,34075294792,-38601879645,63760705736,227600057643,-946902959534,1345975794807,-14090979434,-4358762716,-3850792645,69872985378,-166495112427,127219605128,117057237997,-515229135659,722927378663,1481215119636,-7937100271373,11047463583905,-12201391300,-26160570478,356129746,397506358634,-1730933916292,1871729022772,913668489321,-5033273065912,7112709388120,13945466937353,-77973569009441,109037930856288,50324957361,-270472786675,157767959741,3019087660015,-14764950645592,17418499581217,8911653721992,-51017971454303,73201535389402,169646257367608,-957627401295439,1346855702075779,501122944917,-1941761560739,1204523201525,23839073887461,-115843469483581,133397164698567,93301373022179,-550662790631793,813125674555936,2906286457121033,-17394616493660098,26028377805042221,540587028254,1732208890944,-9851899085077,23035677788893,-40112605213177,-86287667330438,81706274772955,-239957483365425,-13564417129116,2327668686534681,-13923611041318258,20823402679711730],[-9158993599,-4071964491,982451967,25782349670,16912625107,-19722952109,0,0,0,104516659562,-268228194598,417366357611,-14745452162,-4802265391,3035761603,24827747567,37671571105,-89295900953,29325340247,-8947228458,1528518257,232773171981,-976498486390,1402128702996,-19905237954,-4596900623,5199727029,53822380801,-26949220760,-153623932588,94599661569,-362257559181,475808601905,1032950190202,-5468571584133,7744169626809,-15007025726,-26559689793,18457037011,307992150228,-1039158589504,647909191972,573482656754,-3024997704575,4258840404644,6472388698118,-36559448293011,52270557694530,49579236322,-205421061804,88735646244,1915746420140,-8412312724424,8460777493084,3654757063776,-20635781061840,29858268724767,46879611100021,-271587127800478,394202736204011,340521832476,-809538806160,-236119453983,10134402684994,-47118417276182,50986108534340,21852195987629,-126998774080570,187087744682237,365649443019455,-2178383477878706,3246469427940193,396103974014,3504793764927,-12549255818246,14963762671711,-47945877604457,10711141488838,37032710036665,-194161543375604,255099776829079,502793710757429,-2987434973296592,4440296878360861],[-20619240019,-4682572937,11954736129,23069859624,84852381880,-217392524055,0,0,0,296308162927,-1268454166182,1776659076017,-20123493425,-22161876121,53543871339,64875785835,122144203832,-635686940903,98147302603,-195851461806,34477683618,732937312261,-3501488574367,4782478478029,21054014499,-165954622435,243999745962,482380309936,-1156360301985,-332820217632,580463327031,-2498563193266,3024061604998,3226784203972,-17000769375450,23521133740699,220294806200,-716224443844,677632708186,2882329046044,-10610577906075,6954144828834,2511612837741,-12182418280207,16493408183049,16668812534619,-92505732156775,130689868984164,723524100313,-723667863961,-1953745019352,12473043186191,-48792245319251,36200990581497,7192446593486,-33663160114234,46249663952233,86457931748006,-497292556394557,718752071278402,722087990939,12140962290835,-37126166754292,13122270820218,13848391831197,-155933697191510,11438784588231,-30680295027746,7019633209127,151067473871020,-849590277579673,1195671763712370],[29390712337,-245077792344,411842380810,378478806398,-1002636484745,241418759407,0,0,0,671546701665,-2194273522931,2174565673707,325763615548,-1533161710836,2229624353411,2417768395406,-9562250658856,8374660661906,2083560077130,-8834972994610,9744144335016,1680137739413,-4824025502177,3247075746852,1525533101792,-6478688247689,8492967992761,13512511280128,-61087497320395,64621689024508,7351392442821,-33092348550191,41161770745697,7219221319345,-26123908103363,22871087505252,4611870682265,-15176075222623,13850994402392,59230122395087,-273450087571388,292781959463749,7230394814664,-5635536270728,-9163681848139,32705063216882,-140788111833131,140111041509152,3949650347692,29383104963527,-104953889786536,42268918395403,47362529704413,-513695296606394,8086437797725,83225375976918,-271400963869903,61656758473961,-228588332133049,143736807554557],[1886178083237,-8938682394978,12739425083728,12216853023641,-58354630075525,70145388578531,0,0,0,2637752254487,-87776399956,-11957994434260,8060104425394,-38161481742027,53088379105181,69889365854217,-357404365763368,452095803687717,44207511669265,-220619332078579,286812171910516,9464409327667,-4942119657349,-36471496590263,24539056107055,-104449923176487,131438719210393,353546923453696,-1839453573476246,2350824198094946,33155199952973,-29558874894668,-41501871487874,39243900506762,-77201764894674,-94903264086939,20234216981895,43811874038527,-258454376104232,213232624608801,-227474752121981,-1216963603628689,27559992861821,314574901708445,-1070200603876432,57617811105449,-5642380734886,-479909815416696],[33926172760690,-166539104578336,236549803708981,293444605415136,-1591871937267612,2160442423885025,0,0,0,33033942828446,-19109783451752,-208928153462679,99618105294596,-454640670913548,632511138931413,2193897543032286,-12832981311439996,18788690456232802,223635090569219,-475259497972882,-506179803976469,151500131863388,-641140878934941,588892226122578,83156813274696,-54831017959837,-444790184586104,1133590279329697,-6012057451762768,7873170638039546,178139543672573,603121162353269,-3317653701362812,180526573632237,-648500914650344,345535978060490],[124502588437556,-106036603141805,-622686214378627,1563832754494052,-8756644752353708,12259659757853781,0,0,0,245955961192536,-1141058138641260,1237724544294175,144922329323408,512236338835088,-2655527432729367,1441172153709029,-7735761780015570,10300154731599026,1343438017635469,-7037073542083543,9105578003058026,287870064636826,-1423607665220867,1701091337986131],[253553946773890,2520997887021215,-9622061747009124,2068303700913807,-11040668993919187,14593971612150910,0,0,0,154,455,1358]],bc := 0,bk := 2,bQ := [16034620,112],dQ := 2 ,md := 2}
def c7_7 : P7_7.chk 7 = true := by decide +kernel
def P7 : List PieceF := [P7_0,P7_1,P7_2,P7_3,P7_4,P7_5,P7_6,P7_7]
def c7 : chkNF 7 P7 = true := chkNF_of (by decide +kernel)
  (by simp only [P7, List.all_cons, List.all_nil, c7_0, c7_1, c7_2, c7_3, c7_4, c7_5, c7_6, c7_7, Bool.and_true])
def P8_0 : PieceF := { inf := false,bx := ⟨9,13,9,0⟩,L := 5767168,w := 64,d := 2,tab := [[0,0,-1530441,429121,0,0,-3397207,966625,191312,-53647,-1200529,329802,-1245134,344630,-2954435,827750,301840,-75801,-907324,244343,-1000615,275660,-2535357,697873,337150,-68541,-641366,168696,-795300,222805,-2138994,576796,308495,-36839,-405603,103807,-644039,201729,-1769526,467236,238238,8855,-214027,55165,-894850,439043,-1457654,386298,142164,62095,-74492,26125,-7713002,4395204,-1386869,429319,12485,131417,143,22814,-155144187,81919013,-2376022,1009371,-508442,406769,25509,36520,-5576994544,2790543283,-1462516,587345],[298133,-74426,-958496,261547,0,0,-2539174,699094,328416,-65208,-706299,191169,-756701,208351,-2147145,579062,295548,-32054,-478489,129052,-596266,171226,-1777149,467181,222222,14278,-289707,80817,-490721,159588,-1431133,364606,128062,64911,-145904,48642,-582846,256476,-1120372,277310,23221,117007,-51755,34441,-2268486,1207657,-909282,235983,-269005,260865,-15499,42042,-21478457,11119922,-919204,299486,-1841081,1060279,-37961,71643,-291267185,145889106,-599027,185097],[291313,-30514,-542487,151393,0,0,-1780603,467995,215732,16258,-359084,104808,-423148,128062,-1433773,363781,120813,66044,-216139,72193,-359722,127402,-1104246,265496,29403,108471,-117414,54846,-417065,184140,-818642,184338,-122804,173382,-66561,54208,-919105,466840,-597454,129426,-396495,291544,-64185,70466,-4383841,2230690,-457490,108196,-1128204,632489,-97680,97306,-29244600,14653870,-270424,55451],[123211,64372,-283173,95810,0,0,-1103784,264363,28314,107338,-183579,77143,-256652,104973,-809875,178090,-113124,164967,-128326,73480,-305756,145607,-563926,109758,-307516,239932,-116270,84084,-505417,255816,-371151,61358,-576356,342507,-134464,102597,-1298132,653477,-230351,31878,-1006841,515482,-188749,131098,-4554638,2271742,-105765,3234],[-112915,163988,-195162,97020,0,0,-559955,106986,-299475,233871,-176968,103565,-251856,132352,-358424,53493,-529496,315612,-188419,117799,-380479,195635,-204985,17116,-802516,408694,-233453,140954,-647911,319671,-95282,-4488,-1124002,515933,-302863,168278,-1240162,598059,-15851,-18073],[-524414,312180,-252934,139832,0,0,-200981,14454,-778723,395109,-289388,157641,-370018,188144,-88165,-9295,-1044417,474144,-349866,179773,-520113,244959,-14256,-20647,-1282831,532147,-418264,198330,-697895,308374,28622,-23507],[-1034363,468424,-408991,198506,0,0,-12903,-21923,-1253824,516384,-461208,208560,-520575,228250,28116,-24409,-1404788,523666,-504592,207174,-605143,237512,41349,-19943],[-1395625,518485,-542278,215446,0,0,40898,-20284,-1440406,465586,-542597,185097,-573551,190597,30206,-11308],[-1347687,336798,-509773,120813,0,0,-11,11]],bc := 1,bk := 1,bQ := [0,110],dQ := 2,md := 1,an := 65536,m := 8}
def c8_0 : P8_0.chk 8 = true := by decide +kernel
def P8_1 : PieceF := {inf := false,bx := ⟨13,15,9,0⟩,L := 4718592,w := 62,d := 2,tab := [[0,0,548610,-203607,0,0,1094048,-422271,-68566,25443,496966,-182664,494278,-183015,1061371,-409518,-134062,47583,449454,-164943,443187,-165321,1044672,-406755,-192831,63963,412268,-154215,402150,-154737,1085152,-438705,-249416,77454,404667,-162081,398067,-167481,1376897,-621747,-294563,82260,504121,-235071,572923,-288828,3068221,-1644390,-290103,55215,1088787,-599994,1851757,-1073610,15119968,-8880201,-63441,-107487,4611829,-2727846,12196561,-7296732,139886928,-83719575,1518904,-1085787,34578137,-20714985,131986249,-79165143,2629078387,-1576942299],[-129232,44370,444602,-164232,0,0,1030133,-398160,-191823,63072,398258,-148248,394608,-148257,1011235,-394641,-253036,79281,360493,-138303,351967,-137871,1028096,-413037,-310905,91611,344506,-142407,331530,-142128,1163136,-502713,-358338,95526,390105,-184518,388832,-194472,1761367,-870111,-372968,77292,639408,-349785,772393,-443808,4590720,-2572155,-283736,-6030,1713955,-1009755,2851887,-1709127,21289075,-12555036,224135,-342972,7123719,-4258197,16362417,-9799731,159266636,-94581693],[-253787,79614,348759,-133731,0,0,987199,-388674,-315124,93915,310070,-124542,304714,-123831,985806,-396819,-372759,103815,287305,-126072,274509,-123768,1043177,-440712,-420462,105219,301269,-150930,281332,-147645,1271900,-587538,-445392,89991,408227,-232866,399396,-240030,2078463,-1079190,-417655,39753,784924,-477126,907922,-567369,5191779,-2939031,-245080,-100944,2082604,-1268064,3058094,-1870740,19520651,-11374794],[-375888,105570,263753,-114795,0,0,962138,-392409,-431956,111843,234722,-114336,226436,-112257,970736,-407988,-477853,108981,228355,-129069,208116,-123201,1047598,-464976,-506415,92124,267098,-172602,232065,-161838,1289752,-620658,-503947,52389,402855,-275778,359319,-264654,1975956,-1037097,-441204,-28377,762437,-511803,768147,-536112,4019777,-2235375],[-484716,112941,189266,-109017,0,0,931353,-395901,-527308,104283,167474,-117009,154979,-112932,926298,-405162,-554634,82053,169058,-141309,138844,-130716,970846,-444564,-559157,40815,207061,-189819,153373,-170271,1097679,-531873,-529510,-27369,302562,-274428,221619,-245457,1387718,-710631],[-565276,88218,117527,-114606,0,0,851907,-374490,-587281,57114,95274,-128385,78889,-122724,801104,-358902,-587521,6219,88526,-154917,52549,-142758,757726,-348174,-558525,-70605,96469,-194112,39622,-176427,714054,-337554],[-600033,13392,37516,-129771,0,0,676874,-301689,-586678,-54585,8030,-148761,-7987,-144414,558229,-249570,-538649,-154287,-14947,-177597,-42630,-173124,422990,-190125],[-549501,-148257,-48995,-164250,0,0,388795,-171405,-464127,-285147,-78898,-199089,-86508,-201285,210285,-91773],[-319716,-476685,-107179,-254709,0,0,-4,9]],bc := 1,bk := 0,bQ := [-164,126],dQ := 2}
def c8_1 : P8_1.chk 8 = true := by decide +kernel
def P8_2 : PieceF := {inf := false,bx := ⟨15,17,9,0⟩,L := 1572864,w := 50,d := 2,tab := [[0,0,147939,-46899,0,0,286671,-93933,-18494,5862,133681,-41676,132460,-41595,275619,-89577,-36890,11244,118679,-36237,116259,-36162,263935,-84975,-56962,17142,102562,-30390,98976,-30429,251474,-80058,-80168,24312,85099,-24027,80387,-24312,238139,-74784,-103209,30816,66340,-17205,60655,-17961,223871,-69132,-128114,37695,46186,-9915,39632,-11361,208552,-63060,-154764,44757,25402,-2652,17260,-4569,192065,-56523,-183006,51759,2256,5481,-6347,2235,174146,-49404],[-36947,11253,117401,-36192,0,0,263862,-84969,-56971,17097,101230,-30390,100032,-30402,251321,-80049,-78991,23568,83744,-24105,81417,-24264,237912,-74781,-102980,30567,64841,-17310,61563,-17838,223541,-69132,-129598,38364,45296,-10488,40372,-11139,208180,-63105,-156895,45735,24140,-3162,17806,-4236,191651,-56631,-185361,52794,-355,5559,-5961,2655,173698,-49596,-214668,59148,-26926,14856,-31088,9471,154136,-41934],[-79259,23691,82449,-24147,0,0,237822,-74772,-104823,31545,63301,-17313,62273,-17526,223336,-69108,-130596,38826,42708,-10017,41134,-10842,207821,-63057,-156596,45417,21815,-2973,18836,-4080,191229,-56619,-184763,52248,-992,4638,-4942,2823,173349,-49716,-214686,58878,-26038,12885,-30715,10005,153968,-42267,-245792,64713,-55064,22602,-57147,16515,132834,-34182],[-131123,39090,41481,-10224,0,0,207696,-63036,-157334,45759,19098,-2466,19181,-3441,190937,-56568,-185331,52443,-4518,5454,-4456,3399,172965,-49689,-215145,58950,-29608,13551,-29647,10266,153618,-42354,-246204,64683,-56051,21603,-56463,17001,132724,-34521,-277420,68667,-84559,29805,-84222,22959,110093,-26148],[-186504,53064,-5324,4845,0,0,172834,-49677,-215886,59274,-30868,13038,-29907,11394,153462,-42408,-246751,64833,-57254,20865,-56232,17874,132694,-34746,-277800,68643,-83682,27666,-84150,23940,110273,-26616,-307529,69348,-112484,34464,-111263,27894,86497,-18276],[-247026,64935,-57387,19665,0,0,132687,-34821,-278119,68703,-84175,26457,-84073,25071,110626,-26997,-307758,69273,-111467,32151,-111388,29166,86851,-18789,-333209,64398,-138168,35730,-136244,29748,62645,-11028],[-307886,69276,-111680,30711,0,0,86976,-18963,-333306,64296,-137277,33390,-136783,31479,62944,-11436,-349425,49977,-158473,31182,-155915,26085,39455,-5052],[-349423,49884,-157034,28425,0,0,39666,-5310,-347337,19674,-166726,16125,-164467,12786,18215,-1173],[-311637,-37197,-152027,-16908,0,0,-2,3]],bc := 1,bk := 0,bQ := [26,6],dQ := 2}
def c8_2 : P8_2.chk 8 = true := by decide +kernel
def P8_3 : PieceF := {inf := false,bx := ⟨17,19,9,0⟩,L := 4718592,w := 66,d := 2,tab := [[0,0,383243,-108171,0,0,744929,-219195,-47908,13518,360774,-102627,354191,-100962,755603,-227376,-95034,25812,351706,-103806,334637,-98829,827768,-264852,-135968,34137,383626,-124812,351718,-114714,1160429,-425853,-157901,32274,558541,-213993,538472,-211716,2866733,-1237446,-115563,-1323,1339936,-590832,1710181,-775971,13744003,-6391836,201073,-166338,5377959,-2510190,10160331,-4787775,105549776,-49870656,2000565,-1035261,32766040,-15486948,89779103,-42503625,1240361709,-587316771,14595917,-7018200,307637592,-145666296,1185396814,-561402486,28147538846,-13331636568],[-96261,26352,336111,-98037,0,0,777835,-241290,-141380,36621,334801,-103509,323296,-99729,857623,-282654,-177862,41598,376420,-129807,344916,-118503,1126599,-413775,-193078,35145,539932,-214371,484120,-193824,2130728,-892980,-148334,-1260,1103026,-488637,1107160,-499140,6564417,-2994840,93445,-132777,3223217,-1500183,4152864,-1951749,30673795,-14401845,1107301,-631764,12811670,-6043905,22224089,-10511109,200159023,-94510440,5889119,-2914902,68775100,-32500539,160655009,-75943044,1885499372,-889285212],[-182526,43767,331691,-110520,0,0,941080,-326070,-212619,44280,384218,-142812,361336,-133938,1167330,-437292,-219230,32085,542389,-225792,478058,-199620,1821627,-751194,-169431,-8721,979177,-441333,861054,-392472,3946374,-1760292,26919,-121176,2244706,-1049454,2191769,-1034703,11957142,-5548959,653141,-439650,6361870,-3004983,7497038,-3555153,48045592,-22573233,2753056,-1457343,22162088,-10467693,32778827,-15490368,247874125,-116357031],[-233987,38997,423429,-171747,0,0,1334252,-520812,-228550,19080,579571,-254925,531244,-234405,1777045,-735039,-168384,-29106,941219,-436275,801424,-375345,2925416,-1282698,8300,-135333,1787080,-847467,1496908,-718947,6116728,-2793573,450513,-370656,3883466,-1849455,3441239,-1653381,15966601,-7432902,1556937,-923724,9553723,-4530348,9523722,-4533867,49942904,-23299362],[-207206,-10845,676982,-314100,0,0,1996050,-843912,-130626,-69903,986269,-472437,885525,-427707,2622696,-1145529,46052,-180072,1604886,-778356,1311850,-646452,4057175,-1827585,407679,-382428,2839129,-1375884,2191690,-1081584,7289781,-3350997,1120899,-756675,5334200,-2564145,4067867,-1986588,14652944,-6775335],[-33840,-142479,1130842,-558081,0,0,2776870,-1224711,156608,-264312,1600703,-796644,1410457,-710577,3365346,-1508679,493300,-461772,2407437,-1196289,1880002,-956439,4485924,-2040714,1051838,-772506,3696545,-1822725,2602382,-1325439,6220768,-2847357],[365525,-401769,1732503,-883359,0,0,3263996,-1468836,706188,-610551,2267690,-1160361,1967998,-1024533,3403434,-1541646,1212481,-909945,2971162,-1519227,2242360,-1191339,3456219,-1570158],[1056543,-837162,2244566,-1187361,0,0,2744031,-1242351,1544267,-1146699,2533698,-1363230,2177233,-1205217,1859007,-840591],[1995700,-1466793,2032197,-1197288,0,0,-8,9]],bc := 1,bk := 0,bQ := [42,54],dQ := 2}
def c8_3 : P8_3.chk 8 = true := by decide +kernel
def P8_4 : PieceF := {inf := false,bx := ⟨19,22,9,0⟩,L := 9437184,w := 57,d := 2,tab := [[0,0,631649,-152460,0,0,1185026,-293994,-78950,19053,581494,-138870,572211,-137376,1151406,-284310,-156348,35964,529281,-124983,509936,-122031,1116183,-274212,-240448,54144,473363,-110151,443158,-105849,1078849,-263502,-332304,73764,412918,-94104,370810,-88542,1038972,-252018,-433076,94977,347211,-76626,290147,-69057,996063,-239571,-544317,117990,275260,-57384,170160,-32535,948768,-225558,-667851,143019,201158,-38385,-751245,387315,890980,-207099,-807718,171108,119184,-17388,-38605989,18289017,840217,-192735],[-156755,36063,519116,-123408,0,0,1115623,-274113,-241336,54360,462265,-108522,452206,-107091,1077676,-263313,-333718,74097,400791,-92448,379813,-89703,1037162,-251766,-435163,95454,333961,-74988,301037,-71082,993661,-239337,-547159,118620,260891,-55881,214199,-50778,946667,-225846,-671526,143775,184389,-36585,110978,-25182,895495,-211041,-811199,171414,99959,-15435,-113706,55404,838116,-194076,-976651,205317,5001,8289,-2495481,1152684,777210,-176391],[-334208,74214,389756,-90981,0,0,1036549,-251676,-436207,95697,321902,-73539,310959,-72252,992374,-239175,-548847,118989,247802,-54558,224907,-52218,944685,-225666,-673967,144279,168959,-34929,130332,-30726,892923,-210978,-813909,171747,82244,-13626,23239,-6489,836126,-194796,-971843,201654,-14964,10017,-118114,29952,772795,-176589,-1153781,235134,-125784,36693,-504408,176850,702407,-156348],[-549410,119115,236060,-53451,0,0,944021,-225603,-675230,144549,154992,-33480,142243,-32139,891470,-210861,-815971,172161,66050,-11979,37955,-9090,833791,-194679,-974486,202032,-33410,11682,-79998,16335,769791,-176688,-1154152,234018,-146490,38124,-218852,46323,697888,-156420,-1358728,267444,-276920,67869,-411879,94716,616376,-133425],[-816671,172305,51350,-10494,0,0,832965,-194616,-976022,202329,-50221,13212,-65434,14616,768037,-176616,-1156514,234378,-165480,39501,-198455,42084,695165,-156456,-1360991,267318,-297976,68724,-351952,72153,612639,-133731,-1589009,297477,-451365,100656,-535046,106479,518005,-107820],[-1157368,234531,-182694,40770,0,0,694210,-156447,-1362793,267579,-317150,69570,-334535,70434,610747,-133875,-1591478,297585,-472047,100494,-508301,100836,516129,-108756,-1839164,317160,-648859,131094,-703403,127890,407078,-80343],[-1592481,297702,-490846,100476,0,0,515346,-108999,-1841116,317232,-667891,129204,-685368,127818,408325,-82332,-2093054,310356,-857725,147888,-886301,139149,287394,-53919],[-2094038,310302,-872311,142920,0,0,287669,-54936,-2304638,241857,-1038785,123651,-1047688,114840,152988,-27351],[-2357784,34992,-1104740,2178,0,0,-10,9]],bc := 1,bk := 0,bQ := [-98,72],dQ := 2}
def c8_4 : P8_4.chk 8 = true := by decide +kernel
def P8_5 : PieceF := {inf := false,bx := ⟨22,25,9,0⟩,L := 4718592,w := 64,d := 2,tab := [[0,0,264165,-55053,0,0,490071,-104922,-33008,6876,246100,-51039,241276,-50229,482997,-103788,-65566,13023,229723,-47826,219008,-45972,486776,-106641,-100092,19305,220332,-47331,201819,-43929,539186,-127080,-134501,24858,240823,-57816,214985,-53262,848036,-239886,-158088,25704,397329,-117504,409389,-128358,2764080,-931176,-114290,1314,1264851,-433350,1849948,-652572,16991746,-6053490,301670,-158211,6637776,-2370924,13709841,-4927527,152523771,-54835920,3155255,-1196469,48802846,-17550441,137695887,-49560498,1994676780,-717909993],[-65801,13086,223375,-46584,0,0,480654,-104490,-100964,19566,208537,-44262,202094,-43029,495609,-111510,-137722,25929,205897,-46584,189603,-43092,582396,-144477,-172213,30654,251533,-66564,220976,-59472,1030721,-307629,-185873,26883,508750,-163008,496962,-164511,3762019,-1292337,-91431,-17010,1886838,-663120,2457955,-876645,25662775,-9175203,602771,-278226,11065560,-3970512,19905440,-7162578,286681889,-103114503,5648372,-2107071,100906276,-36306153,249686472,-89867502,6393821455,-2301323220],[-138637,26226,190384,-42237,0,0,525626,-124110,-177180,32373,196048,-48015,184264,-45072,633117,-164700,-211546,36027,260250,-75222,224786,-65331,1056949,-319176,-217009,28008,538244,-179757,466803,-158841,2994772,-1018098,-111259,-21564,1705115,-604386,1726857,-619326,13747236,-4885002,471643,-244656,7305405,-2622915,9285882,-3344625,90331531,-32393070,3494532,-1347138,41115658,-14772789,67112909,-24120360,860135976,-308227194],[-215873,37521,201063,-55431,0,0,754967,-210645,-246128,38385,283250,-89793,252898,-80469,1131327,-348219,-242326,25416,565255,-196569,462123,-163053,2449168,-824130,-131165,-28170,1508157,-541485,1260105,-458352,7705741,-2713671,338398,-213147,4900174,-1766322,4585784,-1662192,32262115,-11516994,2137956,-878985,18823661,-6765948,20696160,-7445709,170978924,-60982596],[-267137,34281,351975,-121770,0,0,1419545,-454293,-248237,13788,637809,-230985,547277,-200466,2318655,-779814,-123377,-47475,1428211,-522351,1103201,-410202,5089380,-1776141,285299,-214263,3663961,-1333134,2763502,-1017720,14168390,-5025960,1489718,-671373,10366412,-3742515,8106976,-2942712,46259117,-16413939],[-205430,-18072,822162,-307179,0,0,2750049,-937494,-51343,-93600,1510715,-563805,1253274,-474066,4216843,-1466001,350974,-263394,3134769,-1157382,2229986,-839205,7972179,-2809539,1303460,-637812,6909053,-2520063,4408593,-1636254,16836620,-5941260],[149291,-191178,1819809,-689634,0,0,4493036,-1567962,596447,-384930,3075204,-1154844,2459347,-938178,5838318,-2050191,1497471,-753030,5487605,-2035224,3534130,-1348065,8124390,-2852658],[1128704,-621423,3356385,-1281393,0,0,5133532,-1801044,2108385,-1037529,4902586,-1861173,3785701,-1471941,4253622,-1486242],[3210127,-1530126,4352881,-1721502,0,0,-13,9]],bc := 1,bk := 0,bQ := [-202,90],dQ := 2}
def c8_5 : P8_5.chk 8 = true := by decide +kernel
def P8_6 : PieceF := {inf := false,bx := ⟨25,28,9,0⟩,L := 4718592,w := 67,d := 2,tab := [[0,0,227125,-41670,0,0,418760,-79020,-28373,5202,214060,-39348,209157,-38529,421039,-80793,-56132,9765,206627,-38979,194611,-36756,454908,-92772,-83971,13887,221692,-45990,198095,-41085,647309,-155754,-104171,15003,337230,-85455,305204,-79074,1780607,-521145,-76073,-63,955714,-286722,1086755,-334224,9528253,-3012156,208619,-98379,4506814,-1430577,7029763,-2248569,73731821,-23646348,2036887,-693693,28772407,-9231363,60956734,-19584162,754048881,-242288253,15092461,-4898106,240543093,-77290956,686043865,-220482279,10987882938,-3531397986],[-56472,9855,198412,-37188,0,0,437553,-87237,-85668,14391,198367,-39456,189815,-37602,507974,-111069,-112644,17658,239208,-55053,212351,-48375,829177,-215550,-122236,14670,452343,-126225,393847,-110655,2582166,-780138,-45667,-16812,1506694,-467919,1555105,-488250,14541059,-4624119,468439,-189873,7574466,-2420712,10294029,-3301317,122475491,-39308616,3674922,-1229229,52753582,-16941105,96887469,-31132863,1560333820,-501382125,28737462,-9292833,547553545,-175947804,1367354876,-439422426,38850585464,-12486229776],[-115034,18405,203112,-44469,0,0,630612,-151794,-138215,19755,276378,-70848,251551,-63945,1035813,-283365,-132098,10872,567172,-167382,475922,-140445,2742696,-833085,-12946,-35334,1740886,-547812,1537217,-486369,11472623,-3638160,574141,-233100,7041899,-2253978,7345348,-2357352,66027814,-21155346,3384343,-1146348,35432684,-11373336,46036387,-14785614,501588077,-160929441,18918870,-6146415,227586852,-73041831,376623585,-120867714,5385474360,-1725662151],[-150148,16641,370087,-105309,0,0,1512861,-438102,-118477,-1503,740579,-227952,647420,-199359,3074185,-941013,51686,-65412,1965563,-625365,1601160,-511326,9154085,-2894067,688776,-280881,6365181,-2042118,5391485,-1734498,36474516,-11659464,3050558,-1051992,23989412,-7701228,22860912,-7345431,180175610,-57706254,12588667,-4127526,105300984,-33766497,117734339,-37745100,1093417745,-349338276],[-41904,-35397,1102465,-349794,0,0,4334629,-1347174,204846,-125604,2384647,-766269,2029644,-653994,8615710,-2722122,929189,-371295,6176616,-1988442,4754710,-1535958,23374974,-7453971,3063955,-1072341,18072458,-5808393,13682838,-4406346,77942279,-24913728,9635184,-3199095,58200928,-18661680,45953472,-14737491,296968236,-94624821],[573921,-257337,3323614,-1075176,0,0,10837659,-3435561,1464987,-559575,6750353,-2181078,5541758,-1795653,19005001,-6051924,3634191,-1275831,15653968,-5041773,10963403,-3543228,42406956,-13528782,8978819,-3015000,38974213,-12509190,24471150,-7871391,105656044,-33592707],[2630833,-954270,8532965,-2763306,0,0,21043562,-6702687,5121489,-1779840,15760868,-5088114,12369077,-4005090,30456726,-9702639,10342883,-3488742,31444185,-10109151,19499057,-6298767,49183634,-15610311],[8225986,-2811654,18055559,-5838309,0,0,27903113,-8876673,14166184,-4765050,29259847,-9421632,21957892,-7104924,25701691,-8134569],[21301484,-7117488,27948385,-9015579,0,0,-16,9]],bc := 1,bk := 0,bQ := [-282,108],dQ := 2}
def c8_6 : P8_6.chk 8 = true := by decide +kernel
def P8_7 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 618475290624,w := 58,d := 3,tab := [[0,0,0,34359738368,14607788886,6696996219,0,0,0,57982058550,32845210524,19055630115,-4294967296,-1827262107,-837124533,32808324375,12751053696,4383045918,31735036188,12863073555,5121984564,57243237093,31669067421,17003590389,-9098967708,-3780054441,-1900566567,31158301545,10771035768,1632731211,28799258157,11090743686,3316621644,56475856053,30421243674,14734353348,-14505737562,-5797566540,-2656054035,29405123748,8580497697,-1342971279,25491907206,9253569987,1522092537,55684273698,29225866788,11818368225,-20631747753,-7920252684,-2912243337,27546999516,6103615932,-4507180875,21735773442,7343790462,-164085975,54876893508,27991083924,8428648095,-27642168423,-10115923518,-2527588143,25586006085,3246436782,-7860592971,17428340340,5371973928,-1662066153,54068626107,26651694672,4607060985,-35757514953,-12330015246,-1303518807,23533398585,-126857673,-11419167546,12431861433,3373382988,-2899255905,53285698890,25144764219,309059181,-45280620198,-14461757388,1031335137,21418859430,-4201345026,-15281044551,6556866453,1449341145,-3887692821,52574456502,23382649638,-4568297112,-56644552926,-16291759599,4798620648,19309037490,-9119219247,-20050223130,-465513462,-300669336,-4430735577,52018380657,21204888372,-10134531621],[-9098967708,-3867159294,-1843292583,29947120641,10889018037,2527432281,0,0,0,56428732602,30349910979,14900090733,-14502335499,-6018903126,-2480855121,28027316349,8712453501,-257130675,26724626271,8933302521,699434226,55565345484,29172324654,11990663514,-20624877684,-8312271489,-2575152000,25964375193,6264882657,-3182093073,23065115481,6871478292,-1004406534,54667408383,27937290537,8683119360,-27631425897,-10730602503,-1961242416,23747241879,3463435188,-6232981104,18868494582,4704206841,-2498427612,53740203318,26601179427,4995342441,-35741838789,-13243843611,-401192523,21367743903,185552028,-9387895725,14000277825,2439125289,-3660752457,52797423042,25112959794,895010409,-45256516452,-15799078485,2457177903,18825668181,-3744068157,-12644924472,8275504635,134646993,-4423622607,51866305227,23400239652,-3689543250,-56603469726,-18263172654,7086648339,16139237697,-8470357416,-16376528160,1431722484,-1935466038,-5188016286,50999202432,21356186598,-8895956625,-70428474450,-20244725874,13981663431,13368680559,-13542218046,-23143802175,-6918909390,-3834867159,-4993825284,50297952771,18705167271,-14628287673],[-20622584331,-8442812943,-2463026661,24472622772,6516243684,-2012613255,0,0,0,54597717963,27919107495,8767953612,-27626078700,-11037140964,-1679571369,22020378228,3767711409,-4794940863,20396763567,4175793765,-3548209869,53576530677,26575222203,5188560435,-35732688570,-13788416322,133032411,19342636722,584534889,-7617924504,15668923212,1692144891,-4754213937,52505891685,25093677627,1238816070,-45240251598,-16687402938,3399887709,16420552236,-3260904516,-10280928042,10129139190,-1085020614,-5162207445,51398794476,23399332128,-3097569573,-56567204307,-19710114516,8781894918,13281982488,-8285812290,-12317446080,3590504262,-4545718974,-3865788000,50287905729,21360091212,-7830687357,-70345545894,-22639531914,17083780533,9773484453,-13344500673,-16775768880,-4320862578,-8602624791,-500616234,49221021168,18920064573,-13253471658,-87604374006,-24619976622,28976377266,7137198909,-29343970251,-2791692855,-14552737578,-9998275086,-272061342,48414969405,14790389913,-17131392990],[-35729736633,-13968867951,309056283,17446520511,1084281840,-6085924884,0,0,0,52408951902,25087695633,1350701982,-45233227017,-17121237948,3851302914,14165767701,-2519370936,-8595919899,12068736408,-1763813628,-6968098818,51164055945,23417917938,-2846995029,-56546037423,-20567413719,9774511272,10627663338,-7840760661,-9125246538,5790490641,-5929669935,-5050267029,49863054231,21373205040,-7233891417,-70272439911,-24348047382,19333251828,6725285937,-14829400368,-8146621836,-1737701163,-11397462165,37556595,48532157550,18800318457,-11794252509,-87400083114,-28007984898,33877612170,2176177599,-22055624235,-8716050711,-11084202639,-18060578127,9108786996,47213809596,15777036522,-17191693683,-109899578034,-27579064590,50317734384,-858724110,-49369343904,30119408118,-24031690164,-18300958497,9382458879,46237784706,9810400212,-18107109567],[-56539414476,-20848922874,10096960806,8130198033,-7004128419,-6836497812,0,0,0,49721126166,21385041966,-7053345864,-70235747658,-25194578301,20435302089,3778856352,-14551668621,-3661650612,967109103,-13430629215,-927688842,48187219779,18779611995,-11172962583,-87228521010,-30382082460,37405645146,-1152790497,-24692563548,3058295859,-7739938800,-22759284528,11846405970,46581191253,15318544455,-14858135109,-109173913218,-35201922408,63034324164,-7845320367,-26588881665,-9471637665,-18981111321,-34256551455,32171646600,44888132007,12335538564,-21942181458,-140179932603,-24156539244,74536790751,-11549645298,-76067552034,93529895508,-36164320785,-31029080499,30645503244,43637372892,4192829451,-17992262763],[-87164330067,-31221117027,38662345782,-4333762296,-25790723901,11408885901,0,0,0,46380388788,15270775128,-14484270195,-108762697359,-39369916692,70028790165,-10053180702,-47111666364,41340109077,-14384155194,-43221613698,41466648339,44833132845,7346997126,-10681185420,-137798104347,-48792736521,122628106305,-16458089085,-81288432900,105869714121,-28319200830,-63997816221,85677544602,43292453589,-3141386100,-2780472834,-180562208373,-48702183570,201474039087,-29173526109,-94620003075,210817145853,-52321436955,-58388694165,94766511780,40877082693,-8347501638,-415250208],[-137550794985,-51397608609,126755518401,-21770925480,-80645524722,110775619062,0,0,0,43128539937,-5294068668,1848082446,-179533659186,-60050241819,218659732875,-31475987262,-141858046908,271548897489,-40805468865,-113573918367,196909954218,40909043907,-20049150717,19908579960,-249541004934,-30820744089,348418016496,-56482761816,-143915329413,690639559938,-77809270491,-107746503561,252825410052,37062986382,-27588444408,37382720589],[-248985914895,-36859538970,341878544811,-63269025246,-173084246595,401541490809,0,0,0,36645025356,-33489744174,33598119924,-380533289598,106726375755,474957990954,-116157536415,-148393653687,706058765955,-131374260891,-149519307249,554451862500,30109055886,-56756750886,78144443703],[-745223102622,1153900298259,-391095507870,-360676552500,584152735464,2178,0,0,0,153,459,1368]],bc := 0,bk := 2,bQ := [20615940,90],dQ := 2 ,md := 2}
def c8_7 : P8_7.chk 8 = true := by decide +kernel
def P8 : List PieceF := [P8_0,P8_1,P8_2,P8_3,P8_4,P8_5,P8_6,P8_7]
def c8 : chkNF 8 P8 = true := chkNF_of (by decide +kernel)
  (by simp only [P8, List.all_cons, List.all_nil, c8_0, c8_1, c8_2, c8_3, c8_4, c8_5, c8_6, c8_7, Bool.and_true])
def P9_0 : PieceF := { inf := false,bx := ⟨5,7,5,0⟩,L := 14155776,w := 53,d := 2,tab := [[0,0,-3834378,1126089,0,0,-8439714,2486403,426087,-125145,-3016602,860544,-3109752,891540,-7393383,2142801,698598,-189891,-2315196,643167,-2429406,674622,-6398541,1819908,830223,-199368,-1675242,449199,-1274778,258120,-5438124,1510326,834921,-159192,-1091097,275670,-1212516,293814,-4584249,1243998,787671,-104031,-585225,131166,-1038069,277560,-3757644,986094,834192,-96363,-146502,10449,-768501,215946,-2917890,719712,2150226,-626535,302562,-119394,154575,-124308,-1814130,339876,18988290,-7633548,951183,-337824,7060419,-2964303,2203497,-1257930,24559416,-9956115,1562679,-546885,7551792,-3139317,1994355,-1098900],[691551,-187245,-2427111,681426,0,0,-6421950,1829250,814374,-193293,-1828791,504657,-1907469,529011,-5502357,1536192,797688,-144099,-1263033,337851,-1452060,401949,-4639248,1265652,693252,-64314,-779949,202122,-1153278,336555,-3875040,1036287,580473,9126,-382212,97686,-885087,275130,-3064500,781434,333504,134217,-60912,20358,-661959,226179,-2320191,550935,371547,124686,276264,-69363,-76761,19359,-1605393,328509,1424952,-317412,483543,-111321,681507,-267219,-727191,33372,2125818,-623457,1347759,-434160,6213105,-2551338,1920564,-1004076],[788049,-140346,-1401057,386883,0,0,-4648050,1268433,675297,-57564,-939681,259389,-1084968,313740,-3848472,1022301,487728,49032,-563004,163026,-966681,327105,-3108240,799767,235035,174177,-276750,99576,-653616,235278,-2393523,584118,-61992,307638,-72738,64665,-574830,237978,-1773252,400950,-264708,386667,76599,45792,-443745,212355,-1213866,237330,-399276,427275,195615,31995,244674,-53865,-696141,85671,-467154,427977,482247,-60048,12181833,-5017032,-106947,-101304],[534843,26541,-717147,218916,0,0,-3116556,802710,326484,130572,-440586,158193,-604773,220509,-2464452,616113,3753,274752,-260145,132678,-528741,227610,-1846422,441180,-355131,422145,-153387,130977,-532629,259902,-1347705,299916,-733914,565164,-92691,140427,-565839,295704,-875745,163863,-1120986,698571,-24786,137673,-486297,273780,-470313,50571,-1457379,796176,368307,-10395,986472,-340875,-108162,-50193],[6912,272646,-421956,191403,0,0,-2027727,522504,-482652,479007,-354510,206658,-469422,244458,-1768986,506979,-835029,608175,-334692,232713,-582552,315549,-1074384,258741,-1271484,761130,-335556,257283,-719577,386478,-611901,114237,-1731996,909657,-266571,241137,-806409,421929,-270162,18063,-2112777,1007937,573723,-107109,-169263,140886,10125,-57618],[-878634,627264,-493803,289575,0,0,-1177551,308799,-1331451,786645,-557037,341199,-668871,377406,-703161,156870,-1828035,950103,-595404,368604,-988362,521046,-359235,57402,-2306610,1088451,-580905,360963,-1104894,551313,-107784,-8586,-2667654,1157652,-358884,254529,-1106892,517752,74196,-52191],[-1855818,962010,-848043,470340,0,0,-390879,71739,-2371734,1116720,-857412,467883,-1399626,715851,-159003,13743,-2778543,1204173,-830439,438102,-1305477,625509,10206,-26109,-3014496,1196694,-676620,341712,-1293705,562842,117396,-48141],[-2807028,1216404,-1120122,555120,0,0,-9909,-17631,-3069333,1219401,-965898,449550,-1181871,529632,85644,-35775,-3109752,1102113,-623430,253098,-1193967,462375,130248,-42147],[-3131298,1110753,-924696,363798,0,0,116397,-37071,-2908305,850635,-55296,-74898,-933822,274482,101844,-30321],[-2473524,463374,-436779,-35073,0,0,-27,27]],bc := 1,bk := 1,bQ := [-378,432],dQ := 2,md := 1,an := 131072,m := 9}
def c9_0 : P9_0.chk 9 = true := by decide +kernel
def P9_1 : PieceF := {inf := false,bx := ⟨7,8,5,0⟩,L := 2621440,w := 48,d := 2,tab := [[0,0,290466,-111940,0,0,576682,-230955,-32274,12435,262557,-99380,260416,-98865,552794,-219310,-61396,22215,235267,-87530,226356,-83290,528809,-207735,-91272,31905,208364,-76235,198854,-72785,506517,-197430,-121428,41145,182528,-65920,174292,-64655,487491,-189265,-150053,48745,158243,-56870,160802,-63880,478702,-187355,-164479,46735,144108,-54420,235299,-118435,500100,-203450,-181022,45280,146629,-62510,189540,-97900,440907,-166355,-8012,-75395,136696,-62815,172106,-94865,344558,-102970,-19692,-81420,534653,-318170,197256,-118565,271840,-55100],[-61610,22325,230636,-85340,0,0,528083,-207295,-91869,32235,204535,-74750,182175,-59900,503407,-195455,-122474,41710,178965,-64800,165721,-57740,481652,-185755,-153100,50500,155929,-56735,144283,-52370,463192,-178130,-182976,58065,129713,-46970,125517,-48905,460008,-179670,-209513,62745,109283,-41020,124257,-56580,556886,-241940,-229165,62350,95265,-39025,149830,-80750,366576,-117790,-212607,38680,73428,-31920,146130,-86000,179120,8750,-53907,-74620,91049,-49835,251323,-159870,73427,76695],[-122815,41900,170709,-60210,0,0,479801,-184640,-153850,50900,148637,-53230,144699,-51685,456820,-174375,-184537,58905,125498,-45695,119920,-44450,433897,-164105,-214017,65330,100862,-37455,98939,-40010,409219,-152135,-240169,68835,81036,-32340,95645,-46825,366457,-125730,-256768,65670,84798,-41620,215452,-129905,96743,61130,-223732,31230,43664,-22260,172822,-110205,-163931,243715,214593,-257520,50298,-33945,193218,-131795,-155774,230060],[-184894,59085,122165,-44800,0,0,432237,-163305,-214941,65790,102850,-40175,95934,-37110,406785,-151675,-243063,70395,75090,-30550,73714,-32435,376609,-136610,-267497,71855,53857,-25130,61878,-34545,326041,-106540,-288244,70585,50877,-30755,72279,-50060,160997,5920,-301908,65845,10673,-11495,215158,-145370,-773471,668590,-194813,-16705,68329,-56460,244583,-174370,-292869,317710],[-243492,70580,73300,-30975,0,0,379753,-139395,-268436,72165,49439,-24410,52086,-27565,349825,-125075,-289586,70615,28580,-19925,47701,-35090,309456,-103165,-317072,73330,16230,-20600,26990,-32325,235169,-56435,-377706,101765,19579,-30385,45719,-53010,85950,48450,-228291,-10060,195559,-150360,429049,-304135,73041,47010],[-288014,69335,30746,-23265,0,0,322260,-113025,-300583,61445,10451,-19865,28619,-32960,289541,-97365,-343006,73990,1588,-23495,789,-26585,245613,-73695,-578610,228575,37214,-54385,-13672,-27445,189652,-40830,-85497,-113670,498451,-354715,97786,-110465,181671,-43315],[-311289,50735,-1792,-23945,0,0,263228,-87195,-314339,35460,-9932,-28495,-17671,-25535,230752,-72955,-286401,5265,23494,-58285,-24357,-31570,196054,-57635,636617,-597105,295444,-243635,110380,-131075,183859,-59610],[-276407,-9270,-27755,-27875,0,0,203583,-63995,-187175,-85225,-22260,-35575,-63801,-10035,170520,-52175,256799,-391610,381256,-313440,216537,-206905,156343,-56470],[-57252,-190170,-331667,186005,0,0,126978,-36445,464401,-554590,914562,-665630,693794,-512460,106550,-42475],[1449094,-1217885,3362491,-2237915,0,0,-2,5]],bc := 1,bk := 0,bQ := [0,50],dQ := 2}
def c9_1 : P9_1.chk 9 = true := by decide +kernel
def P9_2 : PieceF := {inf := false,bx := ⟨8,9,5,0⟩,L := 2621440,w := 50,d := 2,tab := [[0,0,240474,-80665,0,0,466980,-162350,-26716,8960,220937,-73295,219312,-73220,452310,-156450,-50524,15740,201849,-66390,198559,-66315,437803,-150730,-74518,22155,183056,-59860,178058,-59855,423680,-145300,-98729,28165,165487,-54220,158924,-54440,411111,-140785,-121756,32935,153148,-51705,150788,-55355,406019,-140440,-136814,32640,164413,-62530,250562,-116295,445815,-165000,-104398,5255,305764,-145865,223626,-106960,846762,-390145,334996,-249035,1420484,-770215,237840,-120625,895534,-419590,350858,-268955,1391216,-759310,253660,-135450,891956,-419960],[-50545,15725,200098,-66330,0,0,437630,-150675,-74157,21895,181076,-59760,179432,-59770,423062,-145045,-96882,27045,162527,-53670,159081,-53685,408770,-139625,-120972,32370,145288,-48530,139106,-48035,395300,-134675,-143216,36035,133619,-46715,121220,-43550,384942,-131395,-154417,32870,145863,-58430,111811,-43360,387779,-135315,-114229,365,293109,-145415,105543,-45030,455484,-175165,272872,-225770,489321,-259910,158200,-79500,878257,-412245,295576,-250535,1402317,-772995,182739,-98815,801612,-371995],[-95571,26285,160741,-53685,0,0,408407,-139470,-111772,27195,142668,-48155,140828,-48105,393817,-133945,-139595,33925,125393,-43280,120312,-42245,379323,-128405,-161756,36835,112833,-41280,98874,-35290,365537,-123070,-167249,29765,115240,-47875,73124,-24040,355363,-119430,-114073,-10795,169548,-83630,51105,-16050,363178,-125655,-20606,-74765,450394,-245640,25886,-6160,445436,-173335,234811,-230010,2787000,-1550275,24642,-10895,584050,-252775],[-137257,32595,122411,-42585,0,0,378436,-127960,-159248,35380,105361,-37985,101233,-36180,362106,-121235,-178307,35845,93008,-36380,73103,-23830,343871,-113035,-171224,21115,92814,-41915,11480,14325,323034,-102715,-5458,-82920,116228,-61005,-25444,29965,308919,-96115,-17179,-89510,213018,-121430,-120601,80760,365734,-129490,376927,-323295,730860,-416600,-137771,83710,370450,-135100],[-164713,28255,83061,-30535,0,0,341963,-112005,-192839,33015,72778,-30555,37510,-5025,315887,-98720,-198730,24925,80119,-40990,-183363,148505,277678,-77280,-149316,-15715,81731,-48785,-175527,122220,232444,-52165,-61789,-78585,114585,-74775,-454314,282940,217742,-46145,1067748,-723055,276259,-173615,-389633,232630,218263,-51130],[-209925,30550,41995,-16175,0,0,277370,-77600,-212110,18825,105710,-60250,-65793,48405,212297,-39495,-183271,-11740,62466,-44810,-218334,133440,98024,28185,-106744,-69435,63641,-55185,-1347714,826415,91373,26870,364085,-351325,126466,-101685,-728552,427470,107194,9310],[-201637,-2055,-1651,-3665,0,0,79429,41060,-140753,-52945,23287,-29720,-95849,45140,-189303,206005,29502,-166870,37109,-50890,-357293,194905,-18001,89610,638186,-529585,87917,-94795,-253242,116270,31337,46730],[21648,-163830,92486,-77660,0,0,105495,27050,442517,-422270,62974,-79790,-20132,-27205,42872,44630,2049380,-1345975,124026,-134985,61857,-95195,30661,33365],[588317,-534870,62711,-99960,0,0,30662,34505,1217513,-924580,140365,-172350,132597,-168370,14557,21555],[1210730,-973825,204519,-248190,0,0,-3,5]],bc := 1,bk := 0,bQ := [-60,50],dQ := 2}
def c9_2 : P9_2.chk 9 = true := by decide +kernel
def P9_3 : PieceF := {inf := false,bx := ⟨9,10,5,0⟩,L := 2621440,w := 53,d := 2,tab := [[0,0,204143,-60410,0,0,389316,-119045,-22683,6710,188860,-55300,186208,-54635,378408,-115085,-43698,12185,174151,-50620,164997,-47115,367274,-110980,-64938,17410,160699,-46705,130455,-31900,356156,-106770,-85500,21900,151311,-44945,115092,-27940,351158,-105660,-102112,24015,156253,-50435,120479,-34980,369082,-115640,-98886,15870,220636,-85645,196514,-77530,377828,-119810,28072,-54340,587796,-272195,713646,-340695,610872,-236640,1571533,-832785,2669357,-1315815,9354394,-4665630,2622104,-1243130,1691875,-899400,4007777,-1987640,6580317,-3282965,2573415,-1219975],[-43819,12230,170202,-49290,0,0,367204,-111005,-65103,17460,155944,-45055,143043,-38460,355802,-106765,-85717,21990,143990,-42125,53380,8850,343019,-101555,-104746,25295,137735,-42150,80475,-11875,337415,-100125,-117523,25135,150452,-51665,119319,-37080,330069,-96705,-106322,12865,247147,-102990,267849,-116280,300364,-78005,-3348,-45040,875423,-419960,413803,-193835,539212,-198415,523749,-314380,6749820,-3359725,1193049,-587630,1712781,-787345,1614069,-864405,6545302,-3259665,2554272,-1271840,2358522,-1112365],[-84912,21540,134606,-37770,0,0,346809,-103880,-100182,22965,127698,-37810,104303,-25185,339258,-101560,-117763,25210,125562,-40165,105237,-30115,334006,-100045,-126190,22800,140044,-50605,164184,-64205,306934,-85130,-99630,3400,210319,-88380,614255,-293100,57168,57040,41348,-71810,521256,-246270,533974,-256630,518810,-184425,541992,-325190,1952957,-964040,992307,-488690,2444965,-1153050,3098206,-1604745,7074015,-3526000,4402391,-2195645,2652423,-1260010],[-90321,11470,113845,-34650,0,0,339535,-103400,-121541,20470,118783,-40885,113213,-38585,346122,-108015,-132214,19880,138782,-53990,144239,-58180,359004,-114555,-88594,-5645,206217,-89865,267972,-123140,379688,-121910,199963,-149285,422478,-199160,426617,-204115,636037,-251215,1000845,-546675,1089061,-532945,1189534,-585830,1414883,-642160,7678138,-3881210,3102667,-1540015,10717032,-5348740,2466169,-1169130],[-140392,24040,122153,-46560,0,0,370845,-121875,-160801,31145,147476,-61520,145525,-61350,418069,-146130,-126426,17895,220390,-98450,218272,-98690,522665,-197850,622324,-339905,439181,-206320,425439,-199980,841450,-357000,1628383,-829785,1059382,-514890,1153461,-560345,1837895,-855275,21695628,-10854560,3259451,-1614370,4415874,-2187730,3617573,-1745710],[-280448,96410,165525,-71500,0,0,504503,-190060,-612656,289720,225622,-98040,209941,-90145,664675,-269625,-1230537,667140,438046,-197370,409753,-180310,1118376,-495470,-78416,103595,1261482,-606215,1516000,-725800,3164431,-1518145,11084945,-5480375,2547680,-1250075,3139725,-1532800,6286327,-3080290],[-2197421,1181670,221705,-84500,0,0,819775,-346100,-6857793,3790935,404117,-160040,422820,-163975,1133163,-501310,-3178839,1814255,2094823,-1006435,3193624,-1542780,1934751,-902520,2964343,-1324310,2299087,-1115265,2821476,-1355970,2882929,-1380255],[-5857547,3253915,477277,-182140,0,0,1222168,-545235,-3401132,1953590,1280687,-588440,1217334,-547405,1465947,-669890,3994326,-1805270,1884905,-903500,1710639,-797280,1651169,-771155],[-2411073,1430335,1145333,-519310,0,0,1245227,-567140,616147,-129215,1505819,-720380,1198653,-555760,917828,-421760],[626088,-175635,1161322,-571340,0,0,-4,5]],bc := 1,bk := 0,bQ := [8,40],dQ := 2}
def c9_3 : P9_3.chk 9 = true := by decide +kernel
def P9_4 : PieceF := {inf := false,bx := ⟨20,23,10,0⟩,L := 1048576,w := 54,d := 2,tab := [[0,0,68746,-17719,0,0,128875,-34228,-7638,1968,63826,-16287,62965,-16145,125514,-33188,-15035,3695,58750,-14836,56971,-14559,122017,-32110,-22978,5530,53379,-13306,50618,-12904,118326,-30969,-31529,7481,47652,-11675,43842,-11162,114327,-29709,-40742,9548,41558,-9941,36563,-9289,109300,-27967,-50450,11631,35265,-8166,28065,-6702,96853,-22512,-57675,12408,30651,-7057,3169,7700,343,25266,-5503,-12838,55880,-17726,-1726690,870376,61367,-2093,-7318,-13864,-466403,243852,-1099170,554646,11986,20836],[-15070,3704,57820,-14689,0,0,121974,-32103,-23053,5549,52370,-13154,51450,-13020,118251,-30963,-31657,7514,46553,-11518,44654,-11265,114302,-29750,-40956,9607,40326,-9769,37382,-9416,110048,-28426,-51018,11829,33669,-7903,29609,-7471,105156,-26824,-61819,14134,26851,-6040,21367,-5393,97856,-24045,-72556,16137,20363,-4353,11427,-2037,78123,-14992,-74308,13952,20794,-5441,-51830,30912,26812,10521,54693,-45259,105746,-40458,-60838,34138,1391,23325],[-31700,7525,45555,-11382,0,0,114265,-29749,-41047,9630,39235,-9630,38257,-9514,110026,-28454,-51189,11875,32444,-7752,30441,-7553,105445,-27038,-62207,14258,25148,-5739,22144,-5533,100218,-25348,-74117,16742,17730,-3774,14099,-3772,92660,-22534,-86504,19097,10153,-1797,15398,-6091,69606,-11970,-95634,19675,7817,-1944,182025,-79417,-113790,78973,-77924,8318,157718,-67850,85105,-38759,-97320,70735],[-51241,11888,31382,-7641,0,0,105459,-27067,-62337,14293,23971,-5631,22990,-5574,100522,-25552,-74435,16841,16226,-3591,14041,-3445,94970,-23789,-87587,19499,7906,-1418,4806,-1391,87772,-21258,-101536,22096,-1054,943,-1984,-578,73763,-15352,-113868,23580,-9261,3031,14408,-9816,22953,9009,-101843,14537,8299,-5574,1899,-6192,-188628,114029],[-74517,16864,15023,-3492,0,0,95189,-23928,-87846,19580,6459,-1288,5289,-1223,89202,-22047,-102414,22410,-2940,1138,-5146,1109,81876,-19561,-118067,25229,-13668,4043,-15438,3134,70832,-15257,-132086,26973,-26952,8159,-20870,2903,46988,-4507,-75848,-182,-45167,15302,-13712,-2492,-22047,29113],[-102596,22468,-4285,1193,0,0,82616,-19974,-118855,25496,-15150,4019,-16100,3868,74533,-17223,-137069,28818,-28789,8008,-28599,6588,63085,-12819,-161532,34737,-50887,16090,-37124,7504,40806,-2924,-297383,97495,-113648,44345,8994,-14551,-27940,30951],[-137130,28753,-29214,7449,0,0,64899,-13807,-158036,32501,-48652,13953,-45329,11633,50213,-7910,-185494,38814,-89839,31236,-53739,12728,16256,7605,-248678,63398,-236114,100659,168594,-85425,-176006,101847],[-182771,37148,-78539,24644,0,0,30638,201,-215984,45415,-168217,66046,-127352,45084,-7435,17294,-268592,64468,-531524,244522,-137351,49489,-103400,62535],[-256168,57527,-353601,154756,0,0,-51702,36584,-257487,58041,-1468587,714921,-340246,150619,-104643,59161],[-362032,104475,-546797,289499,0,0,-1,1]],bc := 1,bk := 0,bQ := [-8,14],dQ := 2}
def c9_4 : P9_4.chk 9 = true := by decide +kernel
def P9_5 : PieceF := {inf := false,bx := ⟨23,26,10,0⟩,L := 5242880,w := 56,d := 2,tab := [[0,0,288015,-64350,0,0,531641,-122070,-31982,7140,269326,-59720,265079,-59030,520350,-119200,-63395,13550,250355,-55150,241919,-53930,509840,-116700,-96865,20250,230799,-50530,219110,-49300,501480,-115100,-132256,27120,211056,-46020,195604,-44780,497949,-115430,-169466,34020,193126,-42420,175082,-41840,496400,-116600,-205744,39780,191111,-45170,187158,-51960,523952,-129040,-221549,36730,318959,-98130,499096,-178020,815431,-243070,-90929,-23770,1891301,-706970,4939635,-1892750,4353603,-1605910,997215,-453950,1865418,-701460,4545368,-1748860,3821150,-1403200],[-63524,13580,245963,-54510,0,0,509674,-116680,-97031,20270,226571,-50070,223142,-49840,501276,-115120,-132120,27000,206399,-45530,204867,-47290,498977,-115990,-168385,33550,186315,-41250,181592,-43240,513641,-123470,-206601,40070,167865,-37850,164027,-41890,508871,-123570,-240280,43900,166124,-41180,207407,-64590,531516,-134320,-226427,28290,291541,-93770,705193,-262810,798620,-239200,79866,-101220,1754779,-661330,3187611,-1225270,3924848,-1443860,3893352,-1581440,1821968,-692460,4625844,-1787280,3489572,-1278840],[-131943,26910,206201,-46670,0,0,498363,-115810,-166381,32770,184500,-41900,211416,-53520,508944,-121780,-198788,37260,163788,-37760,174552,-44640,605078,-160760,-239566,43920,142446,-33720,156082,-43440,537872,-137040,-267595,44450,134064,-35080,262499,-91030,529744,-136180,-184495,750,199055,-65150,1721504,-659780,656926,-187520,385916,-232220,736275,-277450,1846282,-716540,1342977,-453990,1106451,-525270,1788379,-688530,7997432,-3092640,3208579,-1174330],[-192087,34790,169097,-41190,0,0,501280,-120900,-191311,26670,140553,-34410,143322,-36940,513945,-127950,-269456,46520,113439,-28730,121818,-35160,497889,-124130,-295724,44680,98976,-28520,161207,-57790,504315,-129150,-26059,-72870,132251,-47370,520034,-204480,618199,-175730,75075,-127950,312546,-123620,1185555,-470650,1290538,-437360,1049138,-521860,773499,-308930,2507260,-991200,6564146,-2469020],[-417196,111520,102294,-25580,0,0,487758,-120260,-400705,89250,74025,-20350,78221,-23670,473391,-117370,-403705,74850,57182,-20340,96733,-39410,487391,-125670,-313988,23260,72726,-33720,333154,-140480,630653,-184010,-69119,-90770,175491,-81870,2227763,-881310,1718160,-605900,3124144,-1342880,435083,-192010,2069806,-835420,2428918,-883360],[-452871,95170,44005,-17050,0,0,459335,-114950,-481033,88910,22134,-16380,44943,-27310,467758,-121560,-453593,58210,24147,-26290,163100,-84700,546636,-155720,-292883,-27890,78448,-58160,754462,-326840,871192,-284940,733734,-452980,216349,-124830,1034699,-453230,1144372,-395140],[-527868,87260,13876,-24820,0,0,463254,-123780,-518631,59470,832,-31340,106482,-74840,495823,-140910,-375417,-26010,23086,-54320,749830,-340600,602793,-187510,18924,-217080,89015,-98450,817332,-390740,684156,-225420],[-477085,13250,43027,-65490,0,0,479819,-140430,-154786,-150180,21361,-76870,278322,-179740,490763,-151610,-93603,-227290,27086,-106220,986145,-484950,471652,-153040],[-190104,-190220,79991,-131770,0,0,418468,-132960,-139020,-286600,7997,-145590,210164,-229480,297815,-98450],[-23717,-447510,19496,-223520,0,0,-13,10]],bc := 1,bk := 0,bQ := [-354,180],dQ := 2}
def c9_5 : P9_5.chk 9 = true := by decide +kernel
def P9_6 : PieceF := {inf := false,bx := ⟨26,29,10,0⟩,L := 2621440,w := 55,d := 2,tab := [[0,0,123683,-24355,0,0,225120,-45375,-13743,2705,115867,-22620,113779,-22290,219574,-43965,-28211,5485,107509,-20740,103088,-20055,212017,-41795,-45958,9305,98176,-18535,91322,-17520,197696,-36985,-87935,22275,87518,-15780,82232,-15820,159876,-22860,-65681,11535,88200,-16900,163542,-45245,74153,11120,313536,-122560,156550,-41325,1177858,-396455,212226,-33185,343862,-136670,382651,-120135,2190406,-747235,2157442,-702045,1678939,-601090,643464,-210915,2125330,-726700,1863510,-599875,1805202,-649170,2757828,-940855,2095745,-718775,1794172,-575895],[-28191,5460,105219,-20390,0,0,212124,-41865,-44972,8845,95736,-18210,93328,-17830,199238,-37680,-61818,12030,85037,-15595,79785,-14750,166053,-25605,-82273,16380,72442,-12145,64120,-10775,32752,25205,-87079,14940,66832,-10670,65895,-12225,-440463,208080,-21064,-11310,163138,-44430,295988,-92730,-258063,147030,162330,-78475,982865,-327800,2082395,-710375,1861602,-586170,2113561,-755760,978225,-327050,2134873,-730630,1672485,-524175,1888963,-683405,1217700,-410600,2127718,-730880,1543528,-482880],[-61354,11815,82355,-15200,0,0,173608,-28605,-78843,14930,68828,-11580,66149,-11190,104471,-2660,-95812,17645,48000,-4900,43609,-4540,-238380,128900,-95652,14170,14102,7830,17452,4955,-2460408,984380,-13296,-18065,120156,-29060,216131,-64860,-1240531,520760,117330,-67475,894094,-296865,644390,-214700,-105858,108330,669843,-263030,915309,-305440,2322431,-796135,1521922,-464845,972873,-373405,1221759,-412590,2215364,-762665,1412400,-434525],[-96227,17695,49258,-6255,0,0,63359,12835,-109648,18855,12774,6685,23860,1800,-108604,79140,-82519,5790,-78518,42205,67218,-13555,-680647,300570,257444,-115690,59240,-5950,758610,-253350,-458412,222520,267856,-124235,559330,-180300,701428,-235955,327540,-54400,1049887,-399745,844940,-281075,1386543,-475380,904876,-259285,1060151,-410285,1851303,-630580,2357570,-814300,1303650,-401700],[-124368,20230,-79185,40850,0,0,-113178,81555,-112612,12370,-702192,281970,-19727,18620,-238119,132565,36083,-43780,-9694,26940,248405,-76700,78566,24390,189458,-102530,1282398,-426630,566005,-189775,2061325,-661475,582799,-245215,1155751,-388210,2321434,-799415,1559731,-491710,819459,-335465,1430726,-487410,2053827,-712470,1906151,-614560],[-101416,3935,-170981,81010,0,0,-71979,72665,10840,-40475,674104,-214515,131952,-32745,261708,-43980,216122,-118270,954164,-316715,481769,-160190,1084669,-329965,706082,-295895,1234387,-418795,1073962,-370920,1359160,-427350,842423,-353905,1382219,-475290,1374444,-481940,3097764,-1029965],[136370,-90550,544804,-177065,0,0,594697,-161895,530018,-234855,838644,-282890,973390,-332125,1376858,-434405,695122,-302770,1083593,-373080,1036553,-361880,1331071,-421660,882044,-381765,1296037,-453345,1187699,-423765,1762076,-573910],[623263,-277855,950499,-329115,0,0,1293458,-409030,782825,-347375,1092131,-385010,1046150,-371800,1236217,-393120,1012671,-446885,1292855,-464225,1174597,-429395,1268935,-409600],[968195,-431500,1164644,-422865,0,0,1108159,-354440,1281067,-569520,1358884,-506115,1282590,-483400,852910,-275450],[1774194,-788015,1461548,-574880,0,0,-8,5]],bc := 1,bk := 0,bQ := [8,20],dQ := 2}
def c9_6 : P9_6.chk 9 = true := by decide +kernel
def P9_7 : PieceF := {inf := false,bx := ⟨29,32,10,0⟩,L := 5242880,w := 58,d := 2,tab := [[0,0,215440,-37700,0,0,364040,-61000,-23922,4180,200794,-34560,195141,-33390,282788,-33920,-48611,8290,187397,-31930,177223,-30070,305811,-42190,-75136,12640,175479,-29810,164623,-28570,446672,-86480,-103229,17110,164495,-27850,162518,-30220,251823,-20670,-129613,20670,183814,-34560,269867,-64430,-674186,304140,-126334,14660,307036,-70940,2025167,-605930,-6311429,2268610,208416,-95240,2570072,-775580,1845746,-542340,-7935400,2840300,5501806,-1755040,2636793,-794070,6815135,-2089550,-7883879,2829510,5931937,-1895430,3957018,-1204520,5617283,-1711870,-6924935,2510550],[-48854,8360,173518,-28020,0,0,-243923,146670,-75623,12770,162726,-26440,157917,-25630,103054,26340,-104116,17340,151735,-24750,152150,-26400,180374,240,-133723,21870,133042,-20180,179900,-37100,-127714,109060,-160151,25090,93243,-6870,307293,-75170,-2983995,1104950,-141307,14130,54461,14410,2188673,-641870,-33134562,11504380,218543,-103570,2634409,-788410,2003598,-576120,-21143157,7379030,1186536,-411540,2601682,-776780,2210478,-638820,-14219875,5002950,6736932,-2151780,7865519,-2420910,2934699,-866210,-9165389,3293710],[-104292,17380,150144,-25060,0,0,156194,7440,-133912,21880,149097,-26430,173435,-34850,103880,26500,-163595,26050,122063,-18870,347415,-90850,-371467,194630,-190628,29320,51969,4690,488282,-132780,-2907921,1078490,-133512,6780,16446,20960,880266,-246840,-8481592,3002080,1099704,-383060,717674,-194160,4532386,-1381640,-8579016,3045540,1683192,-569880,2466314,-737860,3357374,-1010860,-6888367,2484930,23496208,-7391120,23493022,-7306680,4349476,-1319740,-3672723,1439770],[-162715,25750,261969,-63810,0,0,-179442,127280,-193006,30040,175886,-36640,1259094,-375860,-1406469,557710,-254415,45150,-20318,29920,1497468,-444120,-11017806,3875840,-354053,75370,-6716,29140,1001599,-284610,-7527158,2680220,-88210,-9000,678918,-182120,1797935,-529650,-5630712,2041780,445965,-178150,3961502,-1205380,2007021,-592290,-3021351,1194890,5546338,-1775120,8553367,-2638130,2579970,-769900,-1152367,584430],[-268856,49840,530647,-147430,0,0,-1817167,704430,-516121,129490,171254,-30160,661154,-183360,-4427535,1614550,-1250523,379170,250423,-49170,668188,-178820,-3536270,1336000,-1275618,389320,1764747,-518430,2689958,-805420,-2342690,948000,-754295,223050,2485552,-740980,2342496,-693340,3079213,-763170,951494,-315260,4294570,-1304300,2280564,-671960,1815270,-384500],[-1682875,527850,288663,-61170,0,0,-2332682,932180,-6488436,2178540,745612,-192680,213997,-24630,1779895,-364550,-4347519,1442110,1024783,-277070,1046850,-279500,492440,26600,-1749673,594770,1645356,-470240,2352914,-685060,1471674,-290960,-917877,312930,2660519,-787310,2061579,-592910,1581867,-337230],[-6398018,2142420,447153,-89270,0,0,1590014,-323460,-5217776,1741640,827376,-205740,1894547,-535730,1459867,-294830,-3036418,1030620,1520762,-422780,1823504,-510560,1449395,-302050,-1811491,624090,2160435,-624350,1747108,-485820,1468619,-319410],[-4126211,1395890,2178274,-621260,0,0,1475336,-312240,846883,-173870,3195926,-939940,2132630,-603400,1475950,-323800,-70398,94120,2580699,-751610,2035610,-573000,1367491,-305590],[977838,-220220,2765787,-802930,0,0,1377997,-309230,737184,-159260,2619609,-766810,2520097,-730930,1010844,-227060],[1093224,-286660,2492110,-749700,0,0,-19,10]],bc := 1,bk := 0,bQ := [-284,160],dQ := 2}
def c9_7 : P9_7.chk 9 = true := by decide +kernel
def P9_8 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 3092376453120,w := 61,d := 3,tab := [[0,0,0,154618822656,66753109665,31702695300,0,0,0,257698037970,149249232090,88254357300,-17179869184,-7422738840,-3522521745,148616217990,59247364275,23019135570,144339101235,59348350890,26135600265,255329747370,139684685850,90650102400,-36178783155,-15281973990,-7975577745,142284681180,51447193200,12490201710,132930859050,52221493575,18897627915,252128822220,136841858505,78039497655,-57312149355,-23272495965,-11507547330,135611141760,42800592420,2064330045,120244999410,44864468820,11615980590,248976832725,132670142415,66672138825,-80906368815,-31724722845,-13156663095,128596539870,32632769070,-4234064445,106049787345,37218427560,4695049305,245808466380,128167726455,54270993060,-107470534725,-40381666605,-12930220665,121248602415,22687304715,-19824083640,90044921295,29321299710,-1667655135,242636389335,123378089850,40024422405,-137639361780,-49073641065,-10306292445,113597769915,11103817905,-35410462245,71842992885,21254659515,-7242990525,239514750945,118134120330,24118012395,-172250566065,-57484522350,-4675726260,105715429965,-2525537565,-51483027420,50934326940,13173807960,-11765225430,236545015005,112256302455,6351886755,-212430805020,-65076957450,4707713250,97747198515,-18906399450,-68402397600,26633824695,5349289905,-14907401595,233901390510,105476816115,-13725967320,-259737926760,-70909987995,18701682525,89975782800,-39141792405,-86745953115,-2003350365,-1725002865,-16351823745,231882031800,97351736670,-36880609320],[-36178783155,-15577716825,-7822836630,137498084325,51719284530,15715186200,0,0,0,251946111780,136788083325,78148586925,-57315074985,-23881499775,-11296294155,130238052840,43371993195,4677928335,125120833245,43975737135,8238667860,248564314260,132598255410,66780552915,-80913169710,-32758348770,-12798587520,122524709310,34085799090,-6584350500,111268572570,35863434405,1124756865,245104839990,128100663945,54175467870,-107462584845,-42133966875,-11921132655,114332274540,23659205625,-17814262950,95652159480,27360997020,-5336019855,241560748080,123237474975,40443016995,-137610307035,-51787236870,-8286531840,105643174950,12003759765,-30546719640,77893454835,18511320285,-10887273225,237957826140,117945808380,25282380690,-172198413045,-61436991600,-1251949500,96460374600,-1408340385,-44201299500,57494164365,9416569950,-15220357380,234355974975,112093361190,8443258920,-212355621000,-70634116035,10068302880,86828178105,-17240383890,-58650223410,33784048530,278087760,-17960558085,230866718175,105473770695,-10473699465,-259635858030,-78625662345,26861042520,76872875805,-36494206515,-73952429445,5838543855,-8568663165,-18543908115,227690088345,97741322370,-32096765160,-316268276985,-83945720835,50413671360,66885135165,-60415366500,-91523751390,-27659068335,-16384501485,-16603275510,225187763400,88308933660,-57516774795],[-80987721885,-32381564535,-14172162030,116745885090,34930760805,-2907661815,0,0,0,244869101370,128071154070,54278432505,-107481976335,-42731609715,-12019024800,107768996055,24696714015,-14044321755,101548657530,25886111220,-9598437945,241022455965,123169164885,40733553600,-137599543980,-53297669880,-7345387890,98119323495,13145959530,-25384606695,84269631375,16327763415,-15282342135,237025331325,117835213185,26024148540,-172163995245,-64018509480,896902965,87738093135,-28984005,-37268061570,64422661365,6317534745,-19635453675,232902239670,111979521270,9862642575,-212300018550,-74572363710,13814808075,76580134425,-15375751155,-49634386425,41354633475,-4016144025,-22221824850,228711787560,105450191415,-8132103000,-259559353170,-84361828500,32867031690,64645321950,-33815217105,-62268783750,14164070895,-14386030785,-22556152485,224572301955,97986146400,-28509095835,-316145750085,-92323048140,60068910510,52177501530,-57732300495,-73618309575,-18368488350,-24830722305,-18850340250,220725041625,89039991960,-51975002925,-385401237210,-95843583360,97082444025,39011924070,-85692122100,-91260955755,-58287025980,-33081995700,-12728739150,217589880600,77934513690,-80267972220],[-137597068305,-53781539850,-7076672235,91002784455,14568611490,-20203245045,0,0,0,236714764860,117798840405,26278587990,-172146905460,-65293156575,1931247405,79513005240,1674629370,-30786968520,71751814470,3766103505,-24868797435,232177032990,111921266925,10579675590,-212266053945,-76921886655,16028344710,66952970640,-13214023380,-41413074120,49381140600,-7630402905,-27616027545,227423853945,105427994130,-6720540165,-259508848275,-88159309650,36813718620,53201014245,-30844422675,-51883567380,23015100465,-19441762830,-27855785565,222843668400,96101627445,-23078544570,-316072214415,-98168790960,66707052840,38333745360,-53579059605,-60013153800,-8592643755,-31091937750,-25396826085,217751049045,88419341250,-46435712490,-385211753910,-105275416050,109101459150,22237118775,-82927722240,-66168619785,-47004338250,-44476665705,-13716938385,212950519155,78415094565,-72876847410,-472257734850,-104009704020,165082918320,4373783640,-116181244935,-82443499515,-95728571325,-52625687265,-1724509800,208908387270,65298242070,-105012614025],[-212254656345,-77702667930,16760227815,57900763845,-10663437555,-34046829585,0,0,0,226995374880,105419325330,-6249061530,-259484662980,-90044181180,38760505695,42477570900,-27488622150,-42733318995,32436638505,-23759669025,-34637304555,221474525040,98204780115,-24942654315,-316034935920,-101613483675,70575226245,25378115310,-48651038415,-49107164625,2055975615,-38216451150,-30431302740,221314370805,56017811115,4875984450,-385126048395,-111232791585,116512181460,6335825715,-76450952520,-50844728925,-35182128330,-52629482025,-21351439575,212805936810,61236928305,-41926767930,-471817710855,-115908760080,182345725035,-15298952715,-111353862330,-51072138180,-81649903050,-69193588995,1026933165,205589113965,56661423345,-82279388565,-585363036960,-101872234485,263031116940,-40396751415,-152601755805,-60681092445,-143030244375,-76311560070,22723068600,199647058770,44164158120,-123992674425],[-316029238560,-102715321905,71787993255,13155949890,-42628981500,-40710115170,0,0,0,215011766610,90174032100,-45471879000,-385116207660,-113961931200,119773212075,-8944463115,-65329286040,-46130134770,-22669086825,-58492498815,-33934074975,210238566795,67726901205,-49214625525,-471659004315,-122228086635,191209446945,-33989371110,-100628314425,-35243143650,-67687853940,-74268244215,-19993378860,202877905725,56060809650,-75858320160,-584031354390,-121490819460,296480537595,-64564913115,-138633850395,-32998598955,-125212756680,-98670931875,27016098030,194831890560,43694851455,-111727939770,-739875597165,-72088517835,398964795615,-101493741375,-193642857675,-20674405170,-205867263105,-103529997000,68582147580,187307988255,23808738195,-152552192175],[-471644501355,-124033654845,193610087325,-51951813795,-83321159040,-35107042725,0,0,0,201460045950,59061948795,-78686763435,-583585804260,-129530129670,309890783295,-86479107030,-126890166780,-5619040335,-107849802915,-101469404160,-11366177265,192006622755,46178634870,-109957236930,-735813891720,-118270462095,492789048210,-131412462165,-172299574845,16102099080,-182337221655,-136839872160,78964090785,181654324065,28268097210,-145630788885,-962235699930,-11192906160,675180360000,-190503908280,-247894327125,85793933970,-295044704865,-140359057245,178809652080,171278010990,-3288739050,-178534575900],[-735091101720,-127483852815,511208772345,-158923693485,-146728681245,34753616280,0,0,0,179645991885,30689300790,-144995028660,-955882749780,-83913746175,857977973055,-229523829840,-208848148650,127201468185,-264033078750,-175149489060,162395212095,165295174860,5249042730,-176470198830,-1317384624555,190663807050,1133927918415,-336636978750,-331497017775,416733288345,-438174186345,-185243450670,460784812320,149393444940,-44982464265,-183970341720],[-1313864031375,96720860430,1633170846645,-390952671705,-256620673125,464702529870,0,0,0,143989200765,-32257016640,-190529122770,-1996347916035,1131678090405,1316994517980,-639051111045,-237198969540,935603909280,-723685004775,-39842912475,837221340150,114959409840,-155382398235,17726055480],[-3902663893950,7195096886805,-4946425681725,-1866718686285,3954582173385,-3864837016395,0,0,0,630,1845,5490]],bc := 0,bk := 2,bQ := [103079790,810],dQ := 2 ,md := 2}
def c9_8 : P9_8.chk 9 = true := by decide +kernel
def P9 : List PieceF := [P9_0,P9_1,P9_2,P9_3,P9_4,P9_5,P9_6,P9_7,P9_8]
def c9 : chkNF 9 P9 = true := chkNF_of (by decide +kernel)
  (by simp only [P9, List.all_cons, List.all_nil, c9_0, c9_1, c9_2, c9_3, c9_4, c9_5, c9_6, c9_7, c9_8, Bool.and_true])
def P10_0 : PieceF := { inf := false,bx := ⟨11,15,11,0⟩,L := 34078720,w := 61,d := 2,tab := [[0,0,-8900255,2657200,0,0,-20280715,6127810,890110,-265785,-7301905,2140645,-7606820,2254915,-18037175,5377255,1478230,-411450,-5786365,1658670,-6323070,1850875,-15819375,4633980,1771185,-438360,-4367025,1213485,-5159505,1492530,-13640185,3903510,1689285,-305500,-3032770,799825,-4045600,1150240,-11494275,3183310,967980,120900,-1893775,464685,-3346200,981565,-9488375,2518490,-2406625,1850160,-1006525,233870,-2969070,964275,-7501845,1858415,-1397500,1369485,-122655,-15535,-3010345,1178970,-5154695,1043705,-329160,885170,875810,-326430,-8307325,4226885,962520,-1356485,-476710,945555,3754010,-1442285,-70634590,36521355,523575,-942760,-771290,1054885,3250260,-1139190,-78720395,40334255,34827910,-15315950],[1461655,-405210,-6405230,1915225,0,0,-15898935,4669210,1776450,-444340,-4777500,1370265,-5053295,1468480,-13705510,3930485,1822210,-376090,-3382860,924885,-3970460,1134380,-11534510,3197480,1589055,-196300,-2179580,555620,-3059355,867165,-9321975,2442570,1150695,60970,-1183845,267020,-2373800,689260,-7471100,1835925,509600,397410,-385320,53235,-1963195,631345,-5721300,1267435,89375,601965,256295,-106015,-2488460,1053520,-4164355,778440,-249145,757965,766025,-220935,-13659815,6941805,-2817750,389220,-902135,1100580,1222455,-323180,-217526010,108887090,-2684890,574015,-1285960,1235130,1422265,-331370,-117440505,58870500,181220,-528190],[1849835,-390715,-3702465,1039740,0,0,-11565775,3209830,1747655,-274170,-2497235,666640,-2795455,772460,-9409465,2477280,1314560,-24700,-1479205,365365,-2062125,569985,-6754735,1528605,853840,216580,-672945,144300,-1538745,446680,-5532215,1180140,326235,467675,-48620,-10270,-1207115,398190,-4017390,702195,-100620,650845,403975,-104000,-1270945,533715,-2796755,343785,-432315,781625,709410,-147485,-3510585,1758445,-1780870,70915,76050,596830,913575,-159640,-21567650,10843235,-1055275,-70265,-500825,767195,926900,-104520,-19805175,10022545,-514800,-134810],[1347775,-42120,-1800630,478660,0,0,-7568015,1871415,919685,181220,-983320,250315,-1270230,349895,-5710770,1252745,531765,363805,-351715,89635,-903630,278395,-4140370,748930,-17095,598000,101855,-7215,-677820,255320,-2454920,189735,-592540,822900,376415,-40885,-541905,264550,-1650935,-2860,-813345,878085,523315,-33865,-786045,455260,-869635,-189800,3349190,-934115,621075,-19565,-3135730,1656070,-174460,-334490,79625,365430,432510,104845,-2782390,1564875,-553670,28730],[549510,353340,-645710,189605,0,0,-4277065,805220,19110,576030,-199095,92885,-462605,180895,-2936505,389870,-647075,836810,75140,56485,-418665,217165,-1742585,29055,-1376050,1102205,189280,74230,-496080,291330,-887055,-195715,-1991990,1295970,188110,125710,-694980,407745,-269425,-323960,-1818310,1131390,97760,199550,-902460,528840,-51350,-270335,-2922400,1487265,-243815,371605,1448525,-455975,-1648140,689780],[-649220,835120,-192790,143325,0,0,-1827800,63115,-1435265,1122355,-82875,159770,-311220,230620,-874120,-206440,-2275780,1408030,-129675,227955,-522600,340210,-214695,-359580,-3059290,1642225,-267150,316680,-773825,450190,201305,-414310,-3578835,1734460,-453700,407160,-575380,350090,84890,-223470,-4126330,1806675,-940225,619775,5470660,-2231125,-4723810,2286960],[-2310295,1420445,-347685,290550,0,0,-51220,-432250,-3186170,1691170,-487370,375765,-677430,428675,324805,-478790,-3932695,1875965,-672230,458965,-1064050,574340,582335,-483535,-4373980,1896050,-939120,556660,-1032070,505375,553475,-367510,-4809285,1874535,-1366105,704860,362115,-159250,-456170,213330],[-3969290,1888965,-849160,501020,0,0,644930,-516945,-4392635,1898780,-1078350,575770,-1180140,588835,806000,-499265,-4337060,1665300,-1349790,644410,-1203150,514995,782795,-413660,-4824300,1615575,-1685645,714870,727740,-416975,468260,-208130],[-4158830,1587365,-1399840,627575,0,0,877110,-463190,-2736760,726635,-1620710,639990,-1555515,575575,801710,-378625,-4453670,1140880,-1863225,630435,-1465360,382200,572975,-243230],[-3949725,924885,-1799395,559130,0,0,667875,-291655,-4510870,786175,-1877265,436215,-1806025,363285,391690,-159770],[-4062110,147030,-1649505,93015,0,0,-65,65]],bc := 1,bk := 1,bQ := [-390,1300],dQ := 2,md := 1,an := 262144,m := 10}
def c10_0 : P10_0.chk 10 = true := by decide +kernel
def P10_1 : PieceF := {inf := false,bx := ⟨15,17,11,0⟩,L := 5767168,w := 57,d := 2,tab := [[0,0,618522,-248391,0,0,1233334,-516164,-61854,24838,566200,-224356,565325,-225610,1189893,-494923,-120586,46596,514792,-201443,513267,-204237,1147228,-474485,-173753,63547,464732,-179938,463158,-184866,1105997,-455268,-226582,79266,416241,-159995,416442,-168443,1067169,-437910,-277035,92323,370775,-142593,382022,-160787,1033104,-423940,-319518,99011,331424,-129756,422358,-202378,1010201,-417494,-329769,83490,306115,-126676,1119632,-669999,1020133,-432586,-158358,-51117,321239,-150480,1432594,-890010,1119224,-505648,1733338,-1300574,494451,-277365,6590706,-4246286,1743957,-919072,1840461,-1397297,1315906,-824549,6159555,-3987269,2007527,-1098966],[-116723,43868,514457,-203214,0,0,1147227,-474573,-172101,62271,464260,-181786,463704,-183403,1105752,-455290,-226103,78705,415539,-161876,414957,-165660,1066254,-437602,-278043,92675,369391,-144232,369986,-151162,1030012,-422334,-325218,102344,327855,-130196,333689,-143154,999330,-410982,-360040,102696,294875,-122386,325329,-154165,979466,-406934,-356435,76659,280087,-127094,446727,-250184,988985,-422191,-161976,-74624,317617,-166474,1354975,-856515,1135134,-526108,1967423,-1479940,592137,-360085,1818016,-1176065,2537876,-1443288,2095945,-1592888,2434581,-1569205,6574760,-4275337,2354296,-1334113],[-225936,78518,415086,-163746,0,0,1066040,-437558,-278360,92730,368757,-146179,368716,-148335,1029214,-422015,-327194,103422,326371,-131802,327257,-136961,996744,-409618,-368385,107888,290544,-122364,294702,-132286,970930,-401852,-392564,99935,265934,-120934,281387,-141075,955915,-401368,-377216,64625,262646,-134156,321261,-185449,961336,-414370,-260554,-38335,314376,-183909,545273,-350273,1020312,-462209,202323,-367719,646327,-415998,1297575,-858385,1290682,-646888,2265290,-1735184,4922033,-3201011,2079102,-1387001,2163113,-1221121],[-327738,103708,326108,-134013,0,0,996190,-409365,-371236,109648,289255,-124113,290055,-127039,968962,-400796,-403262,106909,261345,-120747,264785,-128029,949975,-397859,-411817,87571,247770,-127490,259644,-143143,942972,-402952,-359866,26653,258424,-150920,302876,-190883,954944,-420508,-189402,-113608,312974,-203830,526792,-357016,1004725,-462572,72878,-316151,481857,-331848,2213722,-1471404,1187279,-590403,625035,-709434,1355588,-917158,2110384,-1429164,2688860,-1571603],[-406693,109175,260842,-123024,0,0,948692,-397144,-429488,99594,243427,-127435,245659,-131516,938562,-400323,-422241,69531,244457,-144727,252979,-155760,942257,-412632,-291462,-45298,275928,-182963,305827,-211068,965117,-437382,79451,-318769,350436,-250283,457111,-331738,1016439,-480326,290236,-491777,476126,-351934,885036,-633127,1124538,-559526,643747,-760650,779303,-569811,2109582,-1451945,1462081,-787149],[-451754,90101,241485,-145508,0,0,939560,-410993,-466407,77550,260866,-175846,265659,-181797,956506,-432003,-161537,-158081,320762,-234080,340914,-253198,993771,-465905,829289,-838013,430839,-326040,497829,-379159,1056494,-515548,703394,-797841,563514,-433862,718980,-548427,1156095,-588016,1081984,-1087735,787352,-602382,1134316,-845658,1353328,-724482],[-329574,-46486,310555,-230362,0,0,988814,-462770,-66927,-255695,396570,-307032,407347,-317218,1041871,-506099,439176,-625240,531183,-416372,568455,-447359,1118318,-562870,864515,-945956,709612,-555335,798500,-623843,1230690,-640904,1893335,-1661704,987757,-761486,1189906,-907962,1477641,-810337],[176254,-454388,521638,-413567,0,0,1108998,-556600,645197,-803297,692657,-547701,713608,-564872,1192465,-614042,1441398,-1368455,931592,-727155,1000742,-779438,1308302,-688325,3933909,-3037254,1330295,-1015278,1539850,-1162700,1725923,-974325],[1273653,-1259599,931545,-730202,0,0,1254733,-649517,2606566,-2177351,1230063,-949212,1279913,-985083,1288183,-654324,9514702,-6711111,1801976,-1357499,2025473,-1509079,2156586,-1258136],[3428235,-2771164,1557508,-1191234,0,0,728178,-211266,6028208,-4528634,2149398,-1630651,2174195,-1648053,3023551,-1843413],[5769600,-4453196,1984647,-1601842,0,0,-4,11]],bc := 1,bk := 0,bQ := [36,22],dQ := 2}
def c10_1 : P10_1.chk 10 = true := by decide +kernel
def P10_2 : PieceF := {inf := false,bx := ⟨17,19,11,0⟩,L := 5767168,w := 58,d := 2,tab := [[0,0,515728,-181588,0,0,1005694,-368137,-50157,17237,479538,-167673,476699,-167651,980915,-358424,-95819,30932,445524,-155408,438831,-154935,959992,-351142,-141685,43912,412941,-144375,402841,-143847,948070,-349250,-186322,55264,385207,-136565,370210,-135146,961591,-362241,-226732,63162,367893,-135234,340035,-127600,1053612,-420695,-255125,63085,371190,-146300,285966,-102344,1365167,-605869,-242944,38676,412484,-179817,12883,71588,1452403,-659725,-6494,-115709,613067,-305976,-1102893,827277,1832763,-880110,2398340,-1526393,1988209,-1112782,4218467,-2177274,5883039,-3227730,2559348,-1639913,1984396,-1122187,1473636,-565048,5176634,-2826098],[-95975,30976,442850,-155628,0,0,958860,-350559,-142019,44000,414059,-146949,405991,-144056,941927,-345873,-187127,55550,381843,-136730,372412,-134948,936933,-348293,-228826,64097,359766,-132858,343504,-128898,967679,-371547,-262289,66781,354642,-139315,313565,-121341,1135798,-474287,-276934,57552,381265,-164670,219057,-68310,2030173,-996842,-241820,19151,446090,-212630,-512975,405009,1658321,-783827,46725,-164010,667295,-351549,-5174187,3446234,1834471,-881870,2688157,-1712007,1902517,-1078495,-5140035,3462635,5379961,-2939178,2878688,-1844986,1926365,-1105478,-4027355,2748438,4773890,-2599685],[-187384,55638,377036,-135883,0,0,929188,-343915,-229627,64416,353042,-131098,347769,-129921,929389,-349668,-264586,67826,341563,-134112,325391,-128260,955909,-370821,-284604,61369,351876,-150337,296091,-121209,1038467,-424369,-277720,38302,398680,-188309,135995,-26301,1233381,-542212,-212439,-18359,504003,-260744,-1310154,910019,1344156,-608146,125066,-226666,738771,-408617,-17571359,11430936,1640693,-771232,4280765,-2654850,1328755,-763609,-9515731,6245525,3787521,-2024715,3364601,-2152425,1866527,-1090155,-4952985,3311011,4428285,-2411134],[-265107,68035,333966,-131780,0,0,938532,-360965,-286206,62007,339507,-145508,327949,-140492,975539,-388619,-282701,40315,376986,-178464,330439,-153527,1057271,-442266,-237146,-7084,466842,-242528,288369,-135124,1208553,-535898,-115173,-99517,644438,-358226,-120228,125433,1459011,-685795,190289,-297297,984358,-568843,-2437959,1628693,2161554,-1095149,1303324,-967274,1647038,-967934,-1782536,1229657,6470077,-3598133,2101440,-1460470,2422144,-1434191,-444203,389158,5438096,-3013109],[-283448,40535,361847,-171743,0,0,1035979,-430375,-239455,-6501,444902,-232353,416088,-216634,1153144,-505241,-125481,-95865,607751,-340153,498018,-275847,1355141,-629354,109965,-257323,904407,-526548,551931,-310860,1697612,-834746,569474,-550154,1433230,-848727,419287,-215501,2349259,-1219196,1489938,-1113783,2341619,-1392578,925350,-517693,3695201,-2008083,2753810,-1881638,3464851,-2063281,1981613,-1159334,5102456,-2834942],[-126233,-95898,575986,-323642,0,0,1333111,-617320,106764,-256960,857974,-502425,796078,-466752,1630087,-797566,548663,-541585,1350190,-804298,1133160,-676522,2115248,-1087251,1360773,-1043658,2220485,-1326831,1628559,-975458,2977764,-1596188,2802891,-1915012,3716252,-2213838,2488093,-1492964,3837782,-2105345,4810231,-3119677,5211376,-3103518,3874128,-2324883,6602191,-3718979],[549127,-542597,1269741,-759638,0,0,2062962,-1057782,1368434,-1049939,2072786,-1244507,1906641,-1148653,2730919,-1454871,2877404,-1960849,3545253,-2119007,2838484,-1710456,4278958,-2362569,5566048,-3560392,6377011,-3783373,4142094,-2492600,4384609,-2436775,8774075,-5468034,7796707,-4634069,5962097,-3580588,5124368,-2879954],[2905950,-1978174,3149804,-1892638,0,0,3270358,-1779250,5857643,-3730672,5558262,-3313354,4519255,-2713755,4060979,-2250336,11471993,-7031904,12245391,-7214713,6431532,-3854510,4600778,-2577916,16179245,-9817324,11406185,-6763636,8985778,-5373951,4859645,-2744863],[12113680,-7404023,7270775,-4338587,0,0,4378409,-2449568,26153521,-15592984,11825302,-7011576,9864954,-5880721,4642781,-2620013,30245131,-18034533,14623934,-8674380,13600969,-8092293,4454197,-2530473],[33372505,-19845595,14450332,-8579516,0,0,4392508,-2495119,56748130,-33467973,20779638,-12296504,21172438,-12530056,3237664,-1849023],[61467359,-36311066,39069373,-22957374,0,0,-6,11]],bc := 1,bk := 0,bQ := [-28316,18436],dQ := 2}
def c10_2 : P10_2.chk 10 = true := by decide +kernel
def P10_3 : PieceF := {inf := false,bx := ⟨19,21,11,0⟩,L := 5767168,w := 61,d := 2,tab := [[0,0,439119,-137016,0,0,838439,-270809,-43906,13695,410237,-127039,409512,-128084,817328,-262790,-85091,25267,383350,-118338,375217,-117062,795342,-254188,-128881,37653,361685,-112552,342912,-107415,774653,-245872,-165585,45650,356814,-115731,317955,-101882,768810,-244508,-162389,31878,404765,-146740,328570,-115192,867377,-296593,92924,-114884,618357,-264737,541864,-234806,939348,-334796,78884,-121594,1286219,-620972,2475570,-1255221,1158118,-450505,177213,-188265,1774888,-883685,3324792,-1705704,1791937,-784267,653561,-454168,3477567,-1782715,31722731,-16585041,6705259,-3360412,3637311,-2034912,3471522,-1787214,21025044,-10985766,6000497,-2994640],[-85046,25190,378649,-117425,0,0,793732,-253396,-127428,36729,352524,-109439,346385,-107789,766615,-241747,-170576,48081,334758,-105974,315887,-99341,732867,-225654,-212147,58157,341528,-115434,292504,-94732,690471,-202994,-222562,50622,430164,-167915,299382,-105974,665947,-186395,-162472,4994,832199,-384923,430075,-181995,963904,-342001,-12448,-88880,2749570,-1396142,993527,-483087,1169979,-451946,242151,-238623,2515844,-1281104,1152837,-566225,1805502,-788051,1180160,-747648,2765025,-1419616,3584331,-1838584,6122476,-3053567,9615211,-5185411,3425538,-1774322,5382523,-2782384,5540710,-2754246],[-170980,48213,322257,-101112,0,0,726866,-222530,-215372,59642,309156,-100265,294995,-94512,662974,-188463,-279203,82115,325182,-114587,276490,-92345,545233,-121297,-254499,54076,431290,-176209,295742,-109560,287684,30536,-168892,-6567,842856,-398684,500584,-223663,501438,-85657,45878,-135773,2522407,-1286120,569970,-261745,947254,-326942,458107,-369127,2442103,-1252416,622423,-270600,1728158,-743171,2109986,-1253362,2942129,-1523500,3145891,-1583967,5550208,-2752695,26787236,-14200912,4202744,-2194027,5409035,-2774189,5146168,-2549492],[-246480,62909,290243,-98142,0,0,534932,-116314,-261759,57343,322932,-121264,287949,-104456,262944,40898,-214778,17292,438386,-187418,314067,-124245,-925481,732710,-70381,-75152,790803,-379973,451330,-201828,135768,128282,246470,-258885,1562069,-792902,503733,-220748,919646,-305437,867159,-601667,2328462,-1204016,-259051,257565,1800707,-779295,2411419,-1431111,3567571,-1863818,1398942,-613327,3370853,-1612963,8845430,-4825722,5500278,-2888380,5526702,-2804197,4803514,-2375065],[-220599,20108,370865,-154638,0,0,307044,17589,-95296,-62447,576708,-269588,495055,-227117,228074,71148,189657,-229999,1029232,-515438,731613,-354761,762637,-221606,763534,-549615,1877309,-969716,736023,-329395,1545921,-644435,1856047,-1138951,3237183,-1693098,-3447280,2159322,2619318,-1214202,4292505,-2439250,5529529,-2906563,2250121,-983389,4342686,-2129413,10431230,-5684272,8582767,-4520659,11131348,-5728151,6400645,-3220987],[180479,-225577,885612,-440836,0,0,779201,-232705,752103,-545347,1640937,-847077,1476539,-757306,1523779,-634832,1883068,-1159543,3019168,-1580953,2452771,-1262184,2625637,-1222694,4099875,-2343209,5465468,-2875697,3802449,-1910744,4261551,-2088592,8673396,-4766773,9773144,-5147516,9899955,-5125967,6675385,-3364559,20585184,-11040832,14235158,-7502957,26813563,-14027222,9295803,-4750702],[1885393,-1162029,2859079,-1495791,0,0,2628406,-1225367,4125884,-2361139,5350785,-2816396,5172505,-2714283,4300673,-2112165,8566540,-4715557,9926939,-5230346,9785521,-5127947,6810363,-3437291,17333468,-9341772,18716168,-9853602,21799862,-11437822,10358416,-5308061,45369304,-24069111,23511494,-12388442,61094343,-32052328,13252344,-6838414],[8617602,-4744355,9828817,-5176589,0,0,6852557,-3460611,17785031,-9581385,18449047,-9714804,18623962,-9798965,10632956,-5453052,32933861,-17558618,39659532,-20850236,42808050,-22491282,15823284,-8185837,108069236,-56967405,36401090,-19173297,143654732,-75351375,17773098,-9223984],[40196985,-21364431,31972962,-16823642,0,0,16132782,-8348373,50239999,-26677893,42730034,-22491700,76820497,-40348396,23631391,-12293105,96712867,-51087135,43781766,-23082180,366487832,-192123613,21296867,-11091069],[64001911,-33953667,62310291,-32791407,0,0,39582631,-20669583,91292462,-48334792,50823796,-26827834,111507939,-58619726,20391197,-10644040],[98453507,-52200214,49485897,-26204893,0,0,-8,11]],bc := 1,bk := 0,bQ := [-118,132],dQ := 2}
def c10_3 : P10_3.chk 10 = true := by decide +kernel
def P10_4 : PieceF := {inf := false,bx := ⟨21,24,11,0⟩,L := 11534336,w := 56,d := 2,tab := [[0,0,740980,-202213,0,0,1389977,-391732,-74095,20218,692472,-187187,684528,-185878,1356259,-380633,-145142,37785,642795,-172073,626418,-169510,1321415,-369215,-220703,56276,590630,-156255,565410,-152592,1285096,-357324,-301182,75724,535551,-139579,501233,-135080,1247249,-344938,-386594,95964,477481,-122045,435302,-117744,1208798,-332420,-474202,115522,417220,-104049,385022,-108658,1177716,-323059,-538124,122287,358862,-87384,562513,-205029,1233000,-350790,-301375,-10978,327210,-83083,482492,-183810,2406269,-875105,3937475,-1980979,367144,-108086,806480,-348557,2634134,-972994,4007423,-2042942,554185,-203830,1048068,-474573,2355390,-840543],[-145464,37873,634251,-170709,0,0,1321026,-369138,-221390,56463,581451,-154858,573048,-153637,1284221,-357148,-302351,76054,525628,-138138,508390,-135850,1245653,-344586,-388743,96646,466504,-120461,439961,-117315,1205122,-331353,-480448,117964,404011,-101849,368088,-98307,1162128,-317141,-573898,138116,339466,-82940,295801,-80344,1113057,-299717,-638011,142538,275457,-64790,240216,-71170,1018280,-256168,-368434,-8591,237251,-58531,207934,-72468,336637,113179,4046555,-2062610,366436,-128337,587848,-263450,3403697,-1299540,4338422,-2229425,781044,-322949,770684,-357896,2103609,-702746],[-302716,76153,516599,-136906,0,0,1245220,-344509,-389654,96910,456687,-119185,447818,-118129,1204199,-331221,-482603,118701,393031,-100419,374895,-98571,1160863,-317141,-581492,141218,325269,-80476,297795,-78375,1114625,-301950,-682621,162448,255147,-60236,217454,-58135,1062871,-284152,-757227,168817,189683,-42966,140574,-40964,989964,-254859,-541281,38918,147218,-36366,95585,-39259,792547,-156486,3219045,-1718750,266470,-100969,284268,-141625,-35018,293370,5244695,-2682878,1394709,-607816,179558,-85250,-25341,299145],[-483191,118888,383477,-99396,0,0,1160437,-317108,-583483,141944,315064,-79596,305783,-78837,1114080,-302137,-690558,165770,242036,-58531,223525,-57662,1064403,-285934,-801865,188782,168567,-38324,136128,-35783,1009446,-267432,-901552,203247,94661,-18810,50050,-16335,940813,-241945,-892812,164351,35839,-6160,-19536,-5445,819958,-188078,-189912,-196229,129620,-57035,-21550,-19129,471217,-8360,539648,-567380,3292045,-1448392,-1307318,644193,-1206570,890659],[-691951,166298,232890,-58344,0,0,1064296,-286143,-808212,191444,155520,-36883,145223,-36289,1010563,-268697,-930958,216282,74158,-14806,51873,-13585,950539,-248578,-1052488,236709,-12090,8459,-43248,7909,875950,-221331,-1136667,235664,-107285,36278,-118490,19624,747140,-165550,-1051684,153351,-289246,116754,-21004,-33814,297325,61897,-1020147,102773,-2819074,1484252,-5124474,2599168,-5654354,3173203],[-934973,217976,61313,-13684,0,0,951639,-249546,-1070473,244574,-29399,10571,-40400,10681,884676,-226985,-1212877,269764,-130037,38049,-146736,34892,800919,-196405,-1342825,283987,-253313,75933,-226254,46277,665528,-139326,-1420584,269709,-480828,169686,186233,-155815,308616,33880,-1471652,243265,-1571341,727551,-1356489,584045,-1576788,1006797],[-1220498,272932,-143768,38258,0,0,808215,-200849,-1381580,300905,-262926,71346,-274037,70730,711605,-165242,-1547955,325468,-418548,120780,-454220,126962,565955,-104973,-1699501,338910,-701827,234927,-1140454,451374,209686,63690,-1497129,184932,-1586649,665280,-1329170,497717,-1562419,971982],[-1567611,333828,-420557,112838,0,0,600493,-124113,-1786800,376750,-625969,181588,-630871,176671,431786,-55022,-2006146,419155,-1052691,360558,-1006334,321508,146400,72732,-669703,-262944,-2553630,1098900,-1293749,413754,-534383,404349],[-2181824,501226,-895066,267212,0,0,258298,13024,-2973780,833734,-1423050,487608,-1297329,413699,14800,114279,-2314049,440792,-2453140,962951,-1755102,579623,-340844,269489],[-7433252,3084268,-2050696,738474,0,0,-179051,183634,-2821958,696399,-3242223,1279146,-2942438,1114487,-379682,249557],[-4372440,1266199,-6901291,3060563,0,0,-10,11]],bc := 1,bk := 0,bQ := [-60,66],dQ := 2}
def c10_4 : P10_4.chk 10 = true := by decide +kernel
def P10_5 : PieceF := {inf := false,bx := ⟨24,27,11,0⟩,L := 5767168,w := 59,d := 2,tab := [[0,0,311378,-73997,0,0,574235,-140492,-31132,7392,292563,-68948,288499,-68255,561965,-137016,-62034,14245,273112,-63789,264495,-62315,549290,-133430,-95911,21912,252425,-58245,237454,-55341,536029,-129646,-139282,33396,229464,-51810,192066,-40326,521544,-125301,-253407,76956,200941,-42735,-37163,58652,505002,-119746,-1125036,466576,167851,-30019,-62097,64141,524830,-129096,-981511,391149,422699,-135531,9646,28864,789765,-238238,-796174,299926,1448489,-552959,667410,-245971,3435973,-1316733,-331904,96140,2796658,-1097932,6953363,-2814152,3181079,-1211331,1622914,-711821,26167966,-10593066,6468249,-2623016,6262758,-2457246],[-62135,14256,268758,-63074,0,0,549169,-133430,-95736,21736,247944,-57618,243417,-56859,535994,-129756,-131807,29733,225972,-51843,216018,-50094,522663,-126071,-173329,39578,202489,-45562,183417,-41338,510000,-122672,-234630,57838,176900,-38346,133084,-24717,502200,-121154,-378537,113344,151556,-30602,108742,-19338,524057,-131560,-435296,129492,165958,-37334,234953,-76131,691535,-200728,-319635,73491,331701,-95689,1375473,-546799,1569013,-557117,626144,-321145,3412555,-1337006,7466587,-3034537,2554960,-953909,4155466,-1761617,78342053,-31779308,6488802,-2640165,8655033,-3415115],[-134386,30789,221045,-51062,0,0,522487,-126071,-171133,38390,197999,-45188,192945,-44374,509383,-122606,-212048,47135,174007,-39072,163304,-37378,498421,-120032,-258270,57662,149371,-32681,134749,-31031,496541,-121066,-306916,69300,123051,-24893,141262,-39325,536612,-138842,-307078,60269,64760,528,415116,-156926,807204,-249392,21661,-82775,-544090,290323,3443495,-1396945,2916498,-1104983,2629413,-1153042,586407,-150810,3986500,-1623886,3414521,-1297604,5260793,-2212540,8125566,-2954688,4481104,-1825714,8061691,-3135715],[-210865,46497,169189,-38588,0,0,497098,-119592,-251678,54318,145312,-32923,140732,-32538,488229,-117942,-286743,59081,122645,-27742,118324,-29326,490659,-120659,-267888,41228,102629,-22924,130839,-40623,535638,-140019,-226992,13651,70929,-9625,323357,-125301,738515,-221958,515896,-299695,-78935,70598,1782336,-725912,1201104,-405427,9618479,-4013218,-189768,205678,4030735,-1646777,1598441,-547635,10667367,-4392762,-13385667,6489582,4174139,-1699577,1931940,-566456],[-290404,60280,118186,-27841,0,0,482168,-117337,-317068,60401,97931,-23947,98628,-26147,487197,-120615,-303252,43098,81673,-20680,107145,-35783,548306,-145079,-240646,5137,61534,-11616,221466,-87439,954516,-306746,251001,-206987,-116137,83424,660285,-271700,936423,-291027,3468383,-1519067,-2452174,1223123,1715800,-705661,1399296,-450285,17460733,-7112886,-60459501,27930023,3038515,-1233573,1789901,-410751],[-316790,48224,79739,-22748,0,0,471029,-113608,-231652,440,58489,-16588,77665,-26587,445702,-98395,-224879,-16181,57470,-14553,181377,-67749,442365,-83732,135577,-176550,74986,-1628,347717,-140943,623132,-146190,2469688,-1132505,-459290,341077,1625991,-667337,2387758,-841973,5877525,-2463769,-17752086,8389898,2056818,-838981,882106,-123871],[-267115,495,-29236,19228,0,0,182477,27115,-258627,-17996,20728,825,-650800,303567,-535950,368731,-12860,-134002,482263,-172491,-104560,58531,-180414,224653,960493,-541266,108807,55143,954279,-386815,947286,-230802,2480207,-1139237,-508261,697598,1445276,-592944,808028,-132077],[-249187,-39061,-258880,128293,0,0,-4829711,2343627,-75651,-128601,319399,-105226,77189,-16346,-1680423,922911,450237,-359711,223641,-24079,2251150,-914276,1211344,-304205,1201222,-667436,-216060,329714,1694654,-699347,741525,-118118],[-3227,-180994,236095,-78903,0,0,-1013505,624107,277352,-319308,198728,-39457,795614,-320562,75879,149369,688873,-506495,-137572,182501,853474,-362912,228773,64581],[346111,-381733,298492,-106821,0,0,54894,130295,550933,-504196,-145958,110891,269826,-130779,26189,95843],[616655,-600072,-262152,78287,0,0,-13,11]],bc := 1,bk := 0,bQ := [-116,154],dQ := 2}
def c10_5 : P10_5.chk 10 = true := by decide +kernel
def P10_6 : PieceF := {inf := false,bx := ⟨27,30,11,0⟩,L := 5767168,w := 58,d := 2,tab := [[0,0,268477,-56507,0,0,488417,-105501,-26831,5643,253479,-52987,249170,-52195,478512,-102949,-53197,10747,238612,-49610,227882,-47300,467586,-99990,-80472,15818,225434,-46948,201681,-40623,455103,-96316,-107041,20207,218343,-46618,179151,-35585,444193,-92884,-132414,23683,226158,-51832,174834,-37510,464807,-100265,-149340,23507,306926,-83886,275313,-78177,825287,-232056,-116697,4521,787541,-262658,924149,-320276,4415396,-1548162,242877,-135102,4265416,-1540550,2955713,-1069838,4039662,-1410376,4227975,-1604977,3866461,-1397077,10904401,-3989568,8948449,-3210526,4526903,-1724338,3874281,-1402907,9671560,-3543430,7923684,-2835294],[-53360,10791,233008,-48389,0,0,466979,-99792,-80944,15961,216649,-44561,206625,-41602,451862,-95139,-107751,20438,207619,-43571,158726,-26224,429366,-87296,-126438,21450,218130,-49852,140061,-22792,395266,-74107,-147092,22627,241396,-60841,162127,-34650,339188,-50028,-152968,17743,389932,-117887,438180,-139986,529608,-117931,-81090,-16412,1069484,-369820,2305267,-829158,2240588,-744920,333482,-177133,1859739,-662552,8014269,-2927617,2589861,-873642,4662952,-1774410,2594154,-935044,7958404,-2913009,5944784,-2105059,5015012,-1914660,3800679,-1380907,7881109,-2891427,7330770,-2614898],[-108595,20746,178220,-32956,0,0,425117,-85668,-130932,23133,187530,-39039,9634,31416,373020,-65483,-102422,6270,285350,-77583,69372,3036,265168,-21373,-136181,11594,283726,-79431,145317,-29491,-120161,137643,-135454,3509,604199,-199727,767810,-262471,32480,81488,10854,-58872,2981405,-1074524,6988308,-2548568,847334,-221463,513274,-252945,3009850,-1088461,8440209,-3086897,2307547,-761574,5200406,-1982783,3572982,-1298803,8170509,-2994860,13259595,-4781744,5622909,-2150643,6292219,-2300111,7997969,-2939552,11131288,-4005397],[-156000,25938,107443,-11121,0,0,255549,-18095,-158750,19888,165950,-36333,87506,-7480,-88004,122485,-132553,2475,196338,-49632,96111,-13464,-2323657,1033329,-140707,-3278,448198,-145497,433512,-142131,-948395,478016,-12097,-60313,1470093,-524216,2270796,-821832,145042,52910,524044,-268169,4079709,-1485484,7945732,-2909621,2141851,-692912,2859402,-1137488,4463299,-1630970,7722437,-2835822,12842376,-4625412,6144324,-2357223,12818978,-4700091,7674905,-2827858,10434279,-3749108],[-186279,22154,118761,-22638,0,0,-208507,170929,-188785,14333,167915,-43681,122297,-27610,-790651,408287,-166857,-3586,390383,-129140,333463,-110154,-438790,270677,-5413,-74074,1122923,-402347,1341346,-486167,379253,-40887,731623,-357390,3071155,-1121934,6498292,-2384833,2360302,-777205,5701370,-2194973,4220275,-1549196,7297234,-2687069,5226174,-1836120,12623463,-4751417,7524511,-2767523,7138712,-2640143,6100657,-2163557],[-201459,9086,195532,-58773,0,0,-456302,274065,-158594,-17941,461108,-160952,360657,-125356,-24245,106942,45799,-105985,1413247,-515581,932542,-342419,1014749,-282557,750472,-379764,5827206,-2140369,2709078,-1002771,5174976,-1815880,2795929,-1148202,5250632,-1936319,4117641,-1530166,4702533,-1649835,6030207,-2356684,7941289,-2931621,4924951,-1839728,4857849,-1713448],[-69475,-63745,616562,-225038,0,0,466845,-81686,235945,-191169,1427055,-528946,1024116,-383097,1460817,-453739,1059344,-511588,3612856,-1338271,1999036,-751157,3062767,-1048256,2301472,-989725,4971483,-1845855,4091662,-1531673,3609279,-1255551,4147559,-1695254,6712663,-2495966,4324803,-1634127,3957734,-1390290],[877566,-444983,1701547,-639826,0,0,3210890,-1102530,2755184,-1156210,3170745,-1188572,2409115,-912109,3082278,-1062358,3057325,-1295756,4489471,-1684628,3327365,-1265363,3263741,-1136135,4217776,-1758933,7613286,-2846426,3960572,-1519760,3512986,-1235564],[3192459,-1345388,4046479,-1525755,0,0,3078135,-1068199,3763058,-1592437,4654143,-1766017,4101659,-1567654,3099001,-1084193,4912366,-2065778,6592915,-2501334,4521092,-1752234,3060277,-1080409],[4674445,-1978702,4922136,-1894277,0,0,2874499,-1012627,6189310,-2609838,6513270,-2516690,5452797,-2134605,2226010,-790240],[8438644,-3552329,6995098,-2767149,0,0,-16,11]],bc := 1,bk := 0,bQ := [-334,154],dQ := 2}
def c10_6 : P10_6.chk 10 = true := by decide +kernel
def P10_7 : PieceF := {inf := false,bx := ⟨30,33,11,0⟩,L := 5767168,w := 60,d := 2,tab := [[0,0,236129,-44638,0,0,425313,-82368,-23590,4455,224423,-42306,220232,-41580,418672,-81026,-45563,8063,215024,-40832,204653,-38808,413594,-80245,-58771,8437,214736,-42493,192058,-37235,413529,-81169,14587,-20405,249523,-55946,194712,-40975,429364,-87439,-5923,-18370,377836,-100683,223103,-53559,490374,-108801,33271,-36718,517039,-149171,414545,-120802,665436,-168223,322472,-138963,809717,-248952,1355402,-438207,1258897,-367147,1230824,-448261,1684974,-543070,2820124,-930655,3218116,-1021361,5497705,-1877865,3559662,-1170488,7293534,-2426512,8113808,-2654421,11183924,-3781558,5750249,-1903374,10899723,-3633916,10736380,-3529790],[-46887,8492,208880,-39523,0,0,412791,-80003,-70404,12287,201636,-38940,193821,-37103,409772,-79981,-89827,14355,212392,-44473,182758,-36245,415958,-83072,-87938,8899,309411,-78881,189195,-41481,452927,-96470,-56111,-7018,904007,-279290,277704,-74382,594881,-144914,137451,-77418,1008323,-316426,869847,-275517,1000582,-281325,1226759,-447073,1611146,-519904,4443526,-1470920,2573971,-807015,3682187,-1272909,4158250,-1371667,7132336,-2371875,8336196,-2729034,19361287,-6507622,8718801,-2894793,20543426,-6847544,22297119,-7383992,28571039,-9587105,11376615,-3783923,20674171,-6897198,19134466,-6331127],[-95185,16126,189220,-37598,0,0,410908,-81422,-115887,18183,206505,-45529,184432,-39061,426530,-87747,-118087,13585,302694,-79915,209002,-50611,487946,-109395,-47064,-15994,671069,-205205,401461,-118481,715066,-186340,463250,-192687,1586557,-513062,1891177,-619190,1608254,-485375,4710647,-1615889,2984748,-982047,16907992,-5629437,5662117,-1838034,9176613,-3112945,11541940,-3837625,14724543,-4906880,23346421,-7734243,71957857,-24049663,21333680,-7105021,18892223,-6302131,20261220,-6707349,58635671,-19620128,18422044,-6138319,20983120,-7006087,17872249,-5912588],[-134971,19195,217634,-52558,0,0,459934,-100100,-130555,11792,366817,-104907,261133,-70730,557833,-134024,-39482,-25179,1021190,-325875,462585,-141966,909208,-252516,421573,-186307,4544540,-1503425,1474086,-483725,2470793,-774499,2418371,-860354,4138763,-1371568,6440057,-2144252,11502089,-3786475,10429142,-3540306,6624445,-2203883,12947601,-4319392,14679301,-4847183,23743534,-7989707,10768738,-3589498,13995000,-4675451,14781000,-4882823,29310038,-9858519,12613130,-4209018,16388413,-5481432,14058351,-4643782],[-115587,165,426632,-128876,0,0,677782,-175428,-15240,-40755,939278,-303028,640255,-204611,1002428,-285164,361540,-174834,2413973,-798193,1670658,-553212,2020942,-626296,1562378,-584859,3196355,-1062996,7905910,-2637514,5079232,-1647481,4911949,-1712722,4817840,-1607991,8478032,-2835063,7617613,-2495493,10574283,-3613566,8094187,-2705230,9721635,-3257683,13840678,-4571886,15459432,-5258099,10097813,-3379046,15929329,-5336672,12054802,-3978799],[92458,-85173,1013863,-332937,0,0,1228667,-362274,432805,-208406,1835714,-611127,1629222,-543851,1858717,-574134,1349164,-525250,2723946,-911999,3834699,-1285746,3262390,-1044032,3594086,-1287033,4418115,-1482217,5377261,-1807905,4891307,-1589203,6780663,-2365473,10574057,-3540625,6884632,-2319988,7559253,-2480951,10179159,-3518394,10380696,-3483887,9760234,-3290474,8703832,-2865181],[795004,-340571,2045417,-687643,0,0,2141111,-670362,1827704,-698335,2921510,-985512,3210031,-1083676,2974834,-950598,5452824,-1923042,4710249,-1588631,5112085,-1727154,4281002,-1388596,6820256,-2399056,7901533,-2660702,6594773,-2233143,5964450,-1952709,9085231,-3179836,9505029,-3205631,10414698,-3521595,8249264,-2717737],[3054337,-1123606,4298362,-1453727,0,0,3676866,-1187351,6631198,-2336180,7293087,-2460821,8832829,-2976743,5532751,-1809137,7796280,-2750462,8573297,-2898731,8515472,-2885817,6744757,-2216852,9756966,-3438501,9929687,-3365703,9885112,-3362447,11744798,-3888016],[7699971,-2718452,8551458,-2894793,0,0,11148873,-3685099,9193208,-3250819,9353441,-3177911,9304761,-3165547,8699669,-2873508,11491162,-4065314,10802919,-3683581,10563703,-3613478,8924106,-2954402],[11245926,-3983727,10423529,-3562218,0,0,7978341,-2639505,14445364,-5122942,12150787,-4174742,11936199,-4109402,6271461,-2078989],[19376027,-6884053,13880170,-4822510,0,0,-19,11]],bc := 1,bk := 0,bQ := [-458,176],dQ := 2}
def c10_7 : P10_7.chk 10 = true := by decide +kernel
def P10_8 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 3779571220480,w := 62,d := 3,tab := [[0,0,0,171798691840,75125177215,36653577125,0,0,0,283467841745,166940803755,100680602880,-17179869184,-7518817020,-3665357740,165960056790,67621594370,28260652090,161646951180,67956912815,30413560210,281529268790,154258325925,109615081235,-36003744810,-15619054220,-7011246055,159840881750,59888424530,18252461205,150523751950,60524829090,23982414830,278573527595,149823773495,100949309065,-56729022075,-23616719115,-10944297595,153432757500,51498647695,8094126480,138276997155,53024462095,17003069985,275379167360,146723105375,88436609800,-79627560705,-31929051055,-13403302110,146737107165,41821719830,1757235865,124726250275,45318839500,10108860025,272180749720,143216521140,75325437055,-105068861095,-40493476045,-14224382205,139762756595,32559591130,-13518284615,109646077970,37387473805,3578087095,269019666135,139162239810,61159215810,-133529020020,-49187232655,-13030274785,132532436300,22011673475,-28754300850,92752080795,29261543520,-2358135780,265903511830,134598477090,45924506595,-165616271150,-57789227485,-9397757985,125093450625,9947027640,-44399671360,73681604535,21025888070,-7468232585,262883119565,129486501045,29425298595,-202119666760,-65930310655,-2846360110,117534767350,-4026707850,-60790261565,51965115070,12841043490,-11504776195,260055158880,123717718025,11342716825,-244084304640,-72990838745,7132016595,110016226320,-20529705735,-78240669430,26983197945,4985181905,-14200193975,257581322845,117090214615,-8780062335,-292949731085,-77763678355,20719190525,102820405710,-40540949075,-97124973000,-2101613745,-2049817770,-15323872520,255727240010,109248863625,-31593664520],[-36003744810,-15725765440,-7955316600,155086512240,60118758425,20960555440,0,0,0,278411969440,149784986945,100972482215,-56729022020,-24106889785,-11286788315,148164471180,51919329220,10327207275,143116223085,52346291580,13665689510,275019009595,146666200450,88422912930,-79623152785,-32862213230,-13350584335,140865877515,43009244025,-739021745,129873386225,44266402785,6556764720,271578010495,143142195240,75102393025,-105049726485,-42052290225,-13533769975,133177688215,33203341820,-11888648145,115138518110,35847073295,-101774200,268114322080,138992177830,61370627010,-133491431370,-51535379445,-11502583400,125091912000,22474553090,-24519593065,98633427805,27101605740,-6082382460,264617933195,134341857870,46749196725,-165558512240,-61118924790,-6793830945,116613863850,10441722115,-38060965030,80003386485,18083529310,-11135319195,261114778980,129179774405,30983941780,-202040835260,-70489685915,1160689915,107773664295,-3301873520,-52409325265,58789090910,8905642845,-14971623865,257665983850,123424364580,13786947955,-243982729045,-79122288190,13024618475,98646211950,-19307911535,-67652872760,34384531555,-218160140,-17270146025,254381256525,116920916475,-5242483510,-292803556870,-86084094800,29453479990,89387444905,-38406312670,-84000077865,5971715860,-8914150410,-17654988670,251447805895,109399393510,-26679241930,-350568776030,-89100259820,49813000435,80302010745,-61868501805,-101950687685,-27590402675,-16453933210,-15877501145,249185472580,100382305320,-51370820270],[-79670906535,-32682461075,-14345104345,135243214920,43578845145,2725122015,0,0,0,271376297060,143107336570,75160569495,-105055925810,-42644101390,-13590301780,126885002420,33889231255,-8404426745,120876703200,34728388200,-4198654240,267661302425,138905777120,61558902735,-133473360350,-52865663510,-10763222305,117998685970,23170364635,-19840647255,104787466080,25424948450,-10358994085,263847531365,134188838575,47289288035,-165520286745,-63303374750,-5143249595,108550932655,11220377025,-31891987435,86629019400,15700908850,-15515197170,259939110145,128973061140,32048831320,-201983213575,-73727397700,3974188955,98518820125,-2305086685,-44535787505,65953544690,5625788080,-19350125520,255966468945,123204077920,15551147535,-243905442165,-83699680405,17395560270,87901088825,-17886101200,-57782214160,42170053585,-4652751895,-21481202875,251994620570,116765591360,-2564164955,-292700862630,-92441919570,36039184445,76740725160,-36199439595,-71801705030,14480818385,-14823365150,-21538353320,248143551260,109459364850,-22818803535,-350353055745,-98462236675,60669343680,65169141730,-58306784855,-86892280255,-18221012370,-24377558920,-18947777310,244628182920,100931925490,-45965181295,-420002555610,-96752721395,87301149485,53492609775,-85686344920,-104387415550,-57543850375,-32129495090,-13605111410,241836647745,90529786380,-73132436850],[-133468082275,-53296013760,-10546196540,111236248090,24137269255,-15025230385,0,0,0,263590882720,134138035515,47476903760,-165501267800,-64384947165,-4343541070,100880831370,12325548620,-26003672200,93580869250,13802041715,-20507546675,259352230940,128869159155,32588936490,-201948240945,-75661630990,5641637155,89738294855,-973460950,-37231556340,73482860330,2930298855,-24569752185,254949553045,123068017875,16616149220,-243853467880,-86740212515,20284275660,77738471580,-16158594430,-48728072580,50367620875,-8385333055,-26800728570,252047525290,106824901315,13965952000,-292630500140,-96942408915,40666116315,64823274010,-33819422670,-60508460925,23503583015,-20199887510,-26315192420,247303224630,100427025600,-6469142680,-350246512990,-105047874800,68030337870,50970006065,-54676120290,-73184550780,-8285167440,-31334315155,-23923642435,242176001925,95634957770,-33402311195,-419552802295,-108630290780,103261094200,36242486720,-80088960490,-87227487600,-46478550690,-41583417150,-17745517790,237583232810,87933069620,-61751164420,-505525688580,-95851535175,130980609705,20895480870,-112398955900,-103465994720,-93431572795,-48857956950,-8263113045,233890714750,77004335540,-93872363860],[-201936541180,-76304823870,6193781825,81402293885,751761395,-30554747190,0,0,0,254611044270,123022066145,16972120935,-243828110955,-88252377895,21713615000,68119113370,-14048917300,-40519437255,59006756490,-11486767545,-33182002150,250760413750,109744703475,10391407290,-292589028270,-99626424480,43407519815,53709225955,-31809260780,-49333903575,33163333225,-25587991220,-31355343305,256819739440,34909585645,93466540035,-350189468530,-109318702405,72718561300,37832792085,-52257319015,-58353456755,2485026335,-39171880990,-27553413085,246259470105,57823705610,26383287260,-419446076610,-115388539035,111439562685,20239181600,-75307578610,-70440091975,-34580078775,-50800775960,-22907891655,238013333635,65341384625,-22561416405,-504533124370,-114397159250,161819766735,1021748640,-104531241320,-82576004280,-80026100550,-61395369805,-12091300485,231168293455,63871141125,-65187319065,-612198688145,-97296053195,220923612140,-19736699455,-143504220530,-94979459630,-137355837850,-68408076385,5959110520,225759605005,55163011200,-107922118645],[-292581120645,-100483162230,44261994975,42970631990,-27896061875,-41407253250,0,0,0,245485011475,100117639985,-3798041115,-350178962320,-111323581765,74837363645,25153151210,-46890513175,-49637665055,13478335970,-43513984690,-37329677550,243448761985,68074256745,12489981405,-419449781080,-118926417555,115415065865,5299280745,-70963829200,-53761730825,-22021745955,-59121167160,-29359130405,236940721160,59793288060,-11066724900,-504553597075,-120242561175,168984721235,-17427961155,-97371764930,-62511799185,-65825011230,-72377098035,-19142216005,229308438370,55441331220,-46582574225,-611930620400,-109709443360,239835278650,-43180560445,-131661736195,-69855329115,-121058839165,-83613549415,-253203445,221710343470,48717860785,-87494258335,-752743476375,-70368343980,321192871615,-72336995665,-179836150395,-73354490220,-193289669760,-89062259825,30726185820,215074488310,35694359855,-132871038905],[-419473784950,-119932236380,116426394645,-8993176115,-63504834855,-44338841360,0,0,0,235630808380,63711393845,-15961946110,-504723164770,-121900004820,170211677570,-34744709560,-88980190695,-46777903535,-50867070760,-80530343740,-32682380225,227625974565,55797412385,-44204103405,-612220488275,-113185241730,243338292615,-64923409430,-119879943095,-48081749430,-103744285260,-96078891645,-13354739530,218899501205,47216867445,-78861592590,-752439580310,-84506960615,345251303870,-100743096575,-161024053905,-44332277550,-172881639315,-108107646680,19704846205,209819598175,35567474800,-119955730675,-944418142910,-10327284990,479519382815,-143886277150,-223203872045,-24251288765,-267825941295,-110786266140,77093071000,201387215370,15022935895,-164605911965],[-612802121910,-109585723445,234599431110,-85119055615,-107610600240,-30291198080,0,0,0,217802653420,47701914260,-77493964570,-753323836045,-81016117985,334936883930,-126896706420,-142491909505,-20417808730,-150893255315,-124868445295,667454865,207027122940,36563795125,-115163237420,-944864319355,-17215261580,489495743385,-179478957570,-192091722020,7389341245,-241129440695,-136919811215,58865243195,195344684205,19636881990,-156890640170,-1223810068140,138360220570,700699682155,-248545690965,-277427592255,95686409555,-374148239850,-133319550210,177504099410,183769562735,-13212801415,-192499348580],[-945314485885,-16088692345,485271557870,-211814759640,-163297003155,34487015475,0,0,0,193297869985,21405115160,-154702490745,-1224318438310,132845815080,709183459985,-295237926995,-223261292210,125499082280,-336905813310,-176069810565,153771212045,177323638305,-3792337945,-191116109415,-1672468365095,537318705055,950685544215,-420931811685,-357996086745,464274545900,-543870623395,-160825345725,467313640145,159755243395,-56435816580,-197906701300],[-1672755928030,532300534645,959921689540,-486727646570,-250043232120,461635568020,0,0,0,153833245555,-41508386590,-208429771660,-2528671925120,1967790621610,490901897860,-779175597585,-168295323020,894089785270,-883380871175,93506611715,717740645050,122035221880,-168418783830,11624893720],[-4941182701785,10312119790060,-9077122124400,-2249649890070,5134663902885,-5568937093445,0,0,0,605,1815,5500]],bc := 0,bk := 2,bQ := [125985970,550],dQ := 2 ,md := 2}
def c10_8 : P10_8.chk 10 = true := by decide +kernel
def P10 : List PieceF := [P10_0,P10_1,P10_2,P10_3,P10_4,P10_5,P10_6,P10_7,P10_8]
def c10 : chkNF 10 P10 = true := chkNF_of (by decide +kernel)
  (by simp only [P10, List.all_cons, List.all_nil, c10_0, c10_1, c10_2, c10_3, c10_4, c10_5, c10_6, c10_7, c10_8, Bool.and_true])
def P11_0 : PieceF := { inf := false,bx := ⟨3,4,3,0⟩,L := 40370176,w := 51,d := 2,tab := [[0,0,-10329165,3118808,0,0,-23872310,7353962,939092,-283591,-8512350,2522905,-8774535,2615690,-21364805,6499724,1562407,-438130,-6844222,1986523,-7372596,2172709,-18961327,5687605,1887424,-470316,-5293596,1496110,-6050660,1758834,-16664494,4919145,1915298,-378686,-3793405,1022637,-5000842,1457071,-14487242,4200658,1690766,-183337,-2354506,570339,-4070990,1204126,-12239304,3445519,1215291,119042,-1196349,233541,-2822666,816816,-9737959,2578037,342265,610841,20097,-131593,2354891,-1261876,-6115648,1225609,-1551473,1611302,1983135,-819049,3943247,-1803186,1446907,-1820973,-1583043,1753829,2098712,-727342,35200473,-15075907,1795948,-1783628,4884033,-961422,2240315,-664510,23575937,-9995139,1850310,-1629089,5023326,-1028104,2256177,-566643,15303673,-6377371,1697696,-1394778],[1547777,-432586,-7130508,2088240,0,0,-18975880,5692764,1857240,-459074,-5621924,1614305,-5899355,1712557,-16691059,4927769,1871331,-363209,-4212670,1177946,-4797023,1386616,-14536984,4217367,1648878,-172711,-2921996,786786,-3818430,1109185,-12653333,3626469,1216215,101409,-1782319,454300,-3197656,985215,-10388686,2854390,556094,474474,-802109,184954,-2929465,1027719,-7998067,2028257,-1659042,1588356,148533,-73920,-2163854,826672,-4605601,767228,-6766837,4139289,1990835,-715407,-362593,185647,4966192,-3148915,-6705699,4150839,1534225,-394856,2002077,-728497,2072378,-1732192,5856081,-1291752,1528296,-290059,12203576,-5032104,1995455,-1532839,5786011,-1365903,1501577,-195888,6829592,-2686222,1590358,-1200969],[1857702,-358512,-4539073,1295602,0,0,-14506415,4200966,1635249,-170632,-3292212,921074,-3557015,1013628,-12427954,3517052,1237467,82082,-2201661,606683,-2572108,725417,-10455445,2876258,652344,406791,-1285977,360283,-2418339,798413,-8487941,2232692,-434973,958419,-563409,190575,-3375680,1413797,-6539302,1593515,-3236233,2341031,-54362,109186,-2545235,1123430,-4449830,882728,-15100547,8230915,182182,146762,-2276120,1116423,-2208514,97559,-10675973,5969425,375375,165627,238931,102025,-966350,-270655,-6814962,4082386,552860,169323,124586,189651,2053590,-1410717,7087234,-2058980,690998,172557,17094,255640,1138137,-869330],[1249633,73381,-2531144,724493,0,0,-10448284,2870098,763301,345884,-1646953,487949,-1942094,593978,-8572487,2265417,113267,676830,-930083,314930,-1674827,596365,-6805337,1704395,-670593,1055516,-387156,207900,-1716484,731269,-5112261,1169322,-2223991,1787478,-15939,166089,-1648416,790405,-3308921,570185,-5380529,3286899,81081,232694,-1751981,913836,-2086392,207207,-6283277,3642870,125202,300069,-1677060,936166,-1152305,-42966,-6022170,3435278,124047,365904,-1809115,1024793,-257334,-284592,-4062828,2467080,49049,444906,-2015860,1125586,36575,-267113],[342881,564949,-1268883,435127,0,0,-6888805,1740123,-362670,896819,-741818,330176,-1107106,465773,-5441282,1316238,-1221066,1280125,-370909,281743,-1120504,560868,-4065985,917840,-2394700,1792252,-138369,280126,-1197119,664895,-1901900,142296,-3944325,2464077,-93401,345268,-1437513,823130,-1408022,71071,-5141829,2932930,-129206,426888,-1752058,994378,-780010,-64911,-5130433,2837604,-254793,526911,-2141832,1180564,-292523,-144683,-4263259,2337258,-491722,656348,-2611994,1382073,-266805,-10241],[-1304380,1311695,-742434,415261,0,0,-4566023,1147454,-2115421,1643796,-520443,414106,-872256,541464,-4095784,1161622,-3109337,2039576,-386848,434588,-1059905,672826,-2142294,414337,-3987907,2368905,-381150,494340,-1386000,846615,-1120119,88858,-5411252,2898280,-414645,552706,-1862399,1069299,-472626,-73381,-6335329,3177944,-688688,694232,-2513357,1356278,-172711,-84623,-6890730,3262413,-1072841,864556,-3275580,1667666,-761761,333718],[-3249246,2095170,-740278,558558,0,0,-2643256,647339,-4185720,2430736,-676907,589050,-1010933,706013,-1437975,235620,-5315387,2831906,-750288,661122,-1489796,926310,-642026,462,-6349497,3156307,-586663,611380,-2151919,1214290,-159082,-103257,-7184023,3364130,-1141448,847616,-3184951,1665895,-79695,-31108,-7848995,3459918,-1619310,1031415,-4130742,2031337,-2058364,1045429],[-5233767,2784859,-902440,697466,0,0,-712789,32263,-6307378,3124891,-1276044,876491,-1674750,1025409,-202510,-87857,-7208124,3359125,-1453375,946407,-2638174,1434895,90475,-123893,-7739578,3402630,-1699236,1019326,-4614456,2330097,139601,-63756,-8247701,3387076,-2149224,1152767,-5161156,2453836,-273504,200354],[-7223370,3360280,-2031183,1177022,0,0,90013,-126357,-7914676,3466540,-2119964,1174789,-3307535,1718640,230538,-113652,-8333402,3423574,-1883266,1001539,-8473773,4161234,218449,-50512,-8085462,3027717,-2394238,1116885,-6089468,2799412,99176,37653],[-8186948,3344957,-2738813,1367597,0,0,281435,-83853,-7882105,2930235,-1142141,553553,-4237464,1939091,243089,-35882,-6549851,2009623,-2398011,935550,-4099403,1667204,131670,18865],[-6420799,1949178,-2643718,1025409,0,0,161777,2695,-2212980,-276122,-2476166,734888,-2742586,825055,60753,24640],[-2848846,-506044,-2105873,280665,0,0,-77,77]],bc := 1,bk := 1,bQ := [-308,1386],dQ := 2,md := 1,an := 262144,m := 11}
def c11_0 : P11_0.chk 11 = true := by decide +kernel
def P11_1 : PieceF := {inf := false,bx := ⟨8,9,6,0⟩,L := 1572864,w := 53,d := 2,tab := [[0,0,161926,-66927,0,0,321805,-138243,-14717,6081,148324,-60249,148126,-60546,307520,-130191,-28188,11079,134503,-53517,134090,-54123,290089,-119838,-41909,16044,120155,-46509,119286,-47268,263852,-102930,-55953,21015,105370,-39288,103776,-39996,219987,-72810,-69860,25674,91527,-32850,92902,-36075,211507,-69303,-81361,28515,80246,-28257,107111,-49137,213587,-73518,-72161,17412,79974,-31077,319245,-194364,227171,-85452,-94515,27513,146266,-78159,285643,-175881,275641,-120495,-103117,29154,803396,-518388,250280,-156120,569939,-319083,-174756,78381,469248,-294210,202627,-126822,529215,-293328,-646864,436008,54452,3981,102444,-53793,942500,-566097],[-28111,11010,134387,-53907,0,0,291802,-121143,-41914,16014,120204,-47061,120049,-47415,272490,-109458,-56093,21057,105318,-39816,104776,-40377,235507,-84567,-70674,26145,89642,-32100,87940,-32304,120432,-1152,-85187,30939,76078,-26067,75876,-27864,175048,-45066,-99968,35718,63684,-20952,71122,-28560,196558,-64074,-113631,39681,53518,-17346,99128,-51279,211224,-77382,-137308,51087,50561,-18258,297273,-187461,252794,-108033,-168394,68394,75039,-36063,222717,-141606,498910,-274458,-317632,176727,-15508,29721,155627,-98358,438904,-235308,-1612146,1159110,-615198,483372,-38037,46206,1501060,-937155],[-56081,21030,105920,-40776,0,0,259107,-102285,-70627,26067,91446,-34011,91367,-34449,240107,-90924,-85966,31404,76786,-27237,76752,-28224,212225,-72942,-100161,35667,63108,-21312,64284,-23715,208204,-73029,-114875,40074,50150,-15999,54270,-21096,206608,-74937,-132628,46641,37334,-10770,53041,-24519,207812,-78594,-180829,76116,20808,-2574,79637,-46482,227603,-94425,-213161,94047,-14640,20610,143740,-93171,376034,-195513,-510357,314163,-181764,143658,100381,-64641,290108,-138525,-4178608,3082854,-1679580,1272330,-287594,223530,313503,-143307],[-85192,30828,77726,-28482,0,0,234787,-89805,-99934,35436,63936,-22545,64523,-23487,226137,-86130,-114303,39492,50408,-16944,53409,-20133,215204,-81348,-128552,43206,37774,-12072,41197,-16293,206304,-78084,-143153,47076,25275,-7272,35292,-16875,200354,-76803,-159071,52530,3397,4380,53844,-33858,200355,-79380,-219971,91275,-65255,51153,240267,-162387,211071,-88659,-722155,464412,-306810,229005,121472,-83445,187691,-73428,-11356630,8435136,-4139491,3099333,-451216,339906,287057,-126051],[-114224,39390,51490,-18327,0,0,235739,-95316,-128276,42864,38313,-13221,39175,-14439,213578,-83220,-141917,45762,26460,-9135,27455,-11202,200378,-77127,-155150,48183,19411,-8292,19326,-10611,191997,-74259,-170062,51906,-4488,4077,22301,-17610,189046,-74964,-202849,69357,-46211,29931,62564,-49407,175754,-68559,-387283,202584,-169146,116937,128506,-96762,150290,-53250,-2359470,1675017,-1001855,735693,-28632,16443,105978,-21042],[-141838,45615,25897,-9543,0,0,201343,-77871,-154743,47592,13365,-5301,14154,-6588,189574,-72822,-166952,48840,1485,-1602,5141,-5739,181752,-70416,-177779,49083,-15621,5634,4597,-10812,190343,-78936,-182734,45840,-42383,19878,37771,-38577,158975,-60756,-186295,46173,-100235,57345,41310,-46341,130665,-44478,-629333,369753,-327435,221184,176972,-139524,92944,-20928],[-167235,48870,1091,-2319,0,0,176461,-66972,-179766,49950,-11930,1752,-9067,-1068,163633,-61311,-189440,48993,-26486,6720,-14271,-3474,152071,-56478,-166139,25098,-43763,13506,-8275,-13794,129936,-44622,27008,-111174,-69396,26469,5921,-29985,107452,-32952,-184579,28830,-145315,76089,38448,-58338,81256,-18957],[-197683,54579,-22656,2961,0,0,144972,-51804,-223772,65283,-35223,6030,-28869,729,124074,-40707,-183843,27243,-45351,7065,-25219,-8772,97333,-25725,-108631,-33882,-55366,7743,-5763,-29619,81447,-19458,-119055,-36918,-82808,20310,43008,-70830,64142,-12777],[-207044,43098,-37453,399,0,0,91524,-21501,-172312,7761,-39536,-4890,-27098,-14421,46151,6798,-114315,-43947,-35009,-15465,12485,-49920,54483,-5634,-67760,-88923,-46512,-16092,124379,-134871,46563,-6741],[-130033,-33837,-11932,-32460,0,0,46049,660,-46657,-104397,15584,-59874,69560,-97287,45257,-5586,31100,-173031,-7943,-54534,342455,-291291,34116,-5346],[147582,-251172,167680,-173451,0,0,38678,-8367,195881,-303108,37808,-99339,943257,-704592,20638,-4431],[217098,-340488,44867,-120624,0,0,-1,3]],bc := 1,bk := 0,bQ := [-78,72],dQ := 2}
def c11_1 : P11_1.chk 11 = true := by decide +kernel
def P11_2 : PieceF := {inf := false,bx := ⟨9,10,6,0⟩,L := 1048576,w := 52,d := 2,tab := [[0,0,90844,-33208,0,0,177553,-67598,-8259,3018,84578,-30608,85466,-31404,172901,-65578,-16189,5718,78387,-28106,78213,-28546,168186,-63544,-23229,7746,72402,-25776,71535,-26094,163757,-61702,-29245,9038,66601,-23590,65544,-24068,159879,-60202,-32066,8284,60242,-21016,62972,-24028,157134,-59372,-37139,8770,47248,-13928,86652,-39932,156940,-60016,-43085,9806,-14827,26258,283725,-160058,160911,-62798,-47146,10352,-502362,350512,250069,-141838,167456,-65644,51016,-51132,-221760,167624,558725,-329178,379183,-193322,814145,-511694,650017,-365434,1529192,-913704,2231323,-1305946,1288472,-798880,648694,-371900,1509400,-904132,1965994,-1148360],[-15738,5424,78320,-28352,0,0,168164,-63544,-23389,7822,72046,-25876,71695,-25942,163647,-61666,-30379,9694,66258,-23748,65142,-23616,159571,-60074,-34998,10008,61151,-22082,58364,-21076,156270,-58956,-27369,2822,56961,-20990,51468,-18060,154588,-58808,-37305,6010,51780,-19212,74735,-33954,157271,-61330,-41827,5818,41979,-14102,100418,-51612,167252,-68212,-28162,-5296,14906,3416,180892,-102292,205942,-92168,146475,-112942,90414,-43220,1030246,-614372,433359,-229558,220901,-159550,602215,-352582,1003274,-600548,2614643,-1539470,2138518,-1311800,628737,-371150,1467896,-881636,1831524,-1070908],[-31320,10264,65580,-23636,0,0,159476,-60036,-38279,11974,60184,-21836,58993,-21342,155969,-58830,-44073,12850,55786,-20708,50063,-17386,153513,-58262,-46226,11348,52944,-20580,21982,-16,153058,-58884,-48187,9514,52156,-21720,109960,-56196,159665,-63894,-47292,5788,55319,-25174,94737,-49982,174253,-73746,-38327,-2830,70503,-35622,119880,-67852,216492,-100204,-6872,-24436,151001,-85570,284771,-169470,345899,-179030,14511,-36854,601591,-357778,814870,-489788,676755,-378810,239324,-172384,605434,-362296,1995537,-1200482,984064,-564584],[-46019,14038,54475,-20194,0,0,153463,-58286,-52766,15380,51464,-20044,49081,-18706,152612,-58768,-53686,12828,50898,-21456,44459,-17474,154743,-61078,-51780,8396,54205,-25274,62299,-30542,163479,-67450,-45005,866,64988,-33640,74837,-40706,185287,-81742,-31886,-10424,94006,-52980,107650,-63164,246788,-119912,-22795,-17878,184887,-109506,254264,-153832,435608,-234540,-114955,45386,603944,-362824,1527347,-919538,590292,-328752,-40254,-1396,603146,-364780,1523393,-919630,1210024,-702132],[-55569,13974,49116,-20652,0,0,153904,-60640,-54048,9736,52012,-24364,50323,-23486,158807,-64734,-46457,1618,60365,-31438,60641,-32126,170786,-73156,-30036,-11996,78904,-44724,77955,-45234,199288,-91576,-5366,-30408,119044,-71064,112221,-68698,286172,-145108,-9377,-28762,215394,-131160,197974,-122980,697313,-393274,-483140,288124,463949,-282234,465851,-285166,652813,-368134,-138600,61440,592762,-362524,1587278,-961332,2000132,-1178264],[-46892,1848,58006,-30372,0,0,166516,-70632,-28552,-13040,72912,-41636,71857,-41354,180814,-80564,6846,-38428,100920,-60880,95735,-58618,207774,-98184,61731,-75566,154343,-95518,134864,-85276,263426,-133120,106008,-105248,273631,-169802,199457,-127350,388658,-209912,74073,-82158,697088,-426620,317111,-201014,468628,-259668,204884,-166120,671766,-414848,635666,-396064,753508,-432560],[10256,-40592,94866,-57740,0,0,196788,-91628,84446,-89732,134862,-84480,129730,-81884,222542,-108668,203879,-166302,202661,-128110,180856,-116100,263706,-135076,275984,-214384,326362,-205520,249987,-161434,327372,-175124,363498,-270416,604626,-375940,360605,-231934,394427,-217370,534808,-379216,699655,-437010,650371,-410602,487778,-275608],[245048,-191304,185771,-118602,0,0,246949,-125062,551215,-380698,273256,-174472,254646,-163900,282152,-148084,531400,-374936,422221,-267582,337502,-218044,328780,-178136,678373,-469546,846483,-526314,477461,-306990,383981,-213538,951427,-641262,830880,-521788,1031951,-645434,427218,-242012],[615695,-426018,351634,-225992,0,0,311591,-167870,759782,-519856,502712,-321012,455080,-293148,347977,-192038,1112569,-739846,767931,-485122,612151,-393218,385340,-217044,1602207,-1043466,956214,-603888,862271,-550086,404864,-231640],[1168183,-773734,632987,-405054,0,0,371750,-208944,2089810,-1336864,913228,-579152,846329,-539882,387321,-221226,2407535,-1539510,1274651,-802998,1059352,-675736,370931,-214666],[5556201,-3429002,1261091,-795910,0,0,365988,-211760,4069249,-2551474,2054397,-1280406,1436899,-910978,272067,-159110],[4125356,-2603100,1887759,-1191954,0,0,-1,2]],bc := 1,bk := 0,bQ := [10,20],dQ := 2}
def c11_2 : P11_2.chk 11 = true := by decide +kernel
def P11_3 : PieceF := {inf := false,bx := ⟨10,11,6,0⟩,L := 1572864,w := 52,d := 2,tab := [[0,0,116921,-38172,0,0,224237,-76062,-10628,3468,109776,-35586,109068,-35550,219620,-74379,-20597,6420,102972,-33246,101922,-33408,215682,-73098,-30846,9387,96575,-31188,96454,-32280,212900,-72480,-41007,12141,90856,-29571,95071,-33495,212126,-72993,-50498,14340,86285,-28659,101043,-38853,215156,-75621,-58416,15462,83923,-29040,112235,-47208,229815,-84636,-62302,14136,87221,-32610,142156,-65949,315319,-132342,-50931,4203,110991,-47457,324863,-168222,1004490,-509373,66268,-63780,225719,-112044,2064866,-1120152,889495,-447828,1417873,-805452,1181551,-635559,1999225,-1087440,2206835,-1167618,1511486,-861384,1183482,-638928,1958412,-1068570,1989897,-1050597],[-20652,6444,102373,-33297,0,0,215630,-73083,-31111,9528,96227,-31404,96253,-31803,212768,-72435,-41947,12687,90892,-30021,93736,-32379,211764,-72837,-51716,15051,86650,-29319,100680,-38250,213657,-74862,-59498,16095,84002,-29586,125187,-53856,219575,-79131,-64265,15231,84067,-31443,145314,-67248,230103,-85968,-63347,10974,90330,-36801,172186,-84516,256320,-101421,-44886,-3186,116839,-53340,306204,-160452,345364,-151206,88328,-80319,242508,-124119,1676215,-910824,554815,-266739,1558717,-887262,1156929,-625302,1969679,-1074288,2033097,-1074438,1667727,-952155,1171266,-635733,1955443,-1070268,1850473,-976272],[-42523,13029,91912,-30984,0,0,211682,-72804,-55607,17391,89099,-31071,94791,-34596,213437,-74766,-63008,18210,87317,-31845,119771,-50439,219472,-79116,-65952,16299,87231,-33669,197384,-95178,231042,-86544,-64814,11865,90301,-37347,214443,-107091,243434,-94485,-56539,3210,100443,-45027,221889,-113985,264211,-107070,-33780,-13725,131806,-64446,265419,-140823,320003,-138828,64929,-72531,260903,-137361,557982,-303795,537524,-258888,915044,-541713,1135785,-617283,2513792,-1374348,1883865,-994761,1862930,-1064847,1164457,-635892,1977913,-1086216,1729524,-912186],[-82144,29688,99213,-38718,0,0,219069,-78903,-74844,21636,99594,-40851,156148,-72168,230047,-86028,-66678,13140,100718,-43536,421601,-219567,249588,-97893,-55757,2919,105930,-48600,329366,-172092,263975,-107022,-34239,-13419,119644,-58470,287706,-152460,286074,-120438,-6962,-33324,154085,-79842,289245,-156690,340512,-151587,51779,-70905,264334,-142791,398338,-219939,582415,-285090,267100,-194514,670908,-367641,972321,-537183,825643,-419433,554789,-358347,1164772,-640428,1131468,-628659,1623526,-856446],[-71176,15729,141174,-66096,0,0,242717,-94161,-57933,4221,132361,-63564,245278,-125691,262144,-106062,-31691,-14739,135318,-67635,358755,-190665,285750,-120330,21924,-49059,151218,-78975,314879,-170112,314689,-137607,48512,-69150,189321,-102663,313902,-173313,357465,-162540,91968,-99063,326262,-180549,411962,-230952,453686,-216750,216180,-173781,439144,-245652,1352036,-748380,663793,-333222,334518,-246222,647048,-363000,1107050,-620031,2604652,-1393908],[-34320,-13275,190199,-98157,0,0,283827,-119304,14327,-44895,182881,-96900,259136,-139116,318104,-139521,178210,-139902,196804,-107484,315377,-173505,365482,-167001,134076,-122076,224452,-125853,332122,-186774,403656,-189594,151805,-138756,293736,-167292,381364,-218274,460820,-222699,315067,-235752,407404,-233376,588564,-336555,584667,-292356,330903,-253494,507419,-292557,652337,-377373,998527,-520413],[51005,-70518,254917,-139875,0,0,377859,-173781,122670,-115875,254858,-143220,420604,-234357,475917,-229077,143721,-134397,270919,-155733,378814,-216177,487708,-237480,177249,-160668,324318,-189072,401265,-233658,519215,-256827,253285,-211299,508166,-294132,461154,-272331,638065,-324042,306913,-251187,501318,-295893,505246,-303360,718868,-370767],[140028,-132399,339534,-193986,0,0,771688,-392415,166006,-154581,325144,-190464,370306,-215970,603338,-302799,217616,-191928,354233,-211251,450620,-265746,589468,-297681,263541,-227664,440942,-264216,458664,-277074,817018,-424527,319245,-270648,474004,-288879,473916,-293580,680102,-352902],[194610,-179406,362363,-216687,0,0,577724,-291324,238429,-214035,379916,-232086,404602,-246615,566321,-287895,291120,-255429,426920,-264549,432828,-270144,606333,-312858,356182,-306087,460056,-290754,453368,-291108,550907,-286167],[280549,-249702,406336,-254562,0,0,535187,-274116,340320,-297531,432561,-277218,429994,-277152,506091,-261873,418999,-359043,455914,-300102,446981,-298254,426833,-222744],[412632,-355626,442609,-294432,0,0,414375,-216036,511335,-432711,449980,-311352,444989,-310359,267082,-140406],[638875,-531960,423966,-315594,0,0,-2,3]],bc := 1,bk := 0,bQ := [-26,48],dQ := 2}
def c11_3 : P11_3.chk 11 = true := by decide +kernel
def P11_4 : PieceF := {inf := false,bx := ⟨22,25,12,0⟩,L := 6291456,w := 57,d := 2,tab := [[0,0,396163,-113682,0,0,744328,-221016,-36012,10332,372169,-105834,368501,-105234,727371,-215118,-70274,19248,347722,-97968,340199,-96810,709916,-209076,-106454,28572,322194,-89784,310655,-88134,691863,-202842,-144722,38328,295400,-81204,279581,-79098,673434,-196524,-185200,48504,267232,-72192,246036,-69228,656357,-190950,-227617,58890,237938,-62880,201097,-53634,653052,-192024,-267687,67338,208977,-53946,36171,27342,765236,-248280,-254628,49392,187478,-48624,-1675135,954462,2014504,-848820,515093,-332682,158242,-37272,-872055,517410,1432101,-571482,414656,-297168,-317789,229362,805939,-324282,1049058,-385776,427406,-317796,2862961,-1315938,748280,-323736,1111142,-415968],[-70406,19284,343810,-97356,0,0,709737,-209034,-106752,28656,318031,-89166,314192,-88620,691431,-202734,-145198,38460,290945,-80574,283099,-79554,672403,-196194,-185938,48720,262382,-71520,250357,-70122,652674,-189432,-229180,59448,232228,-61968,215623,-60186,632800,-182712,-274949,70566,200493,-51930,177289,-48882,615405,-177282,-322306,81516,167145,-41382,124784,-30228,613173,-179154,-363381,88470,136028,-32136,3397,27258,676647,-212346,-317282,52332,120492,-29916,161226,-56412,651374,-202200,267626,-243528,346307,-137742,751848,-350028,527778,-137304,286044,-268632,8849487,-4223610,715295,-343842,923344,-328296],[-145353,38502,286854,-80028,0,0,672167,-196134,-186271,48810,258025,-70986,254039,-70530,652045,-189246,-229753,59610,227530,-61428,219450,-60660,631058,-182076,-275992,70896,195143,-51270,182957,-50406,609356,-174696,-325189,82650,160453,-40314,144578,-39804,587551,-167394,-377209,94674,124495,-29118,106589,-29850,567803,-161178,-431189,106458,89205,-18594,101673,-35730,553659,-157554,-465533,107322,45770,-3480,612543,-290106,513257,-139686,-432881,74850,-85358,64824,793565,-384918,106993,77730,-426254,54348,1024718,-478320,704105,-351726,325191,-40446],[-229931,59658,223315,-61014,0,0,630748,-181992,-276388,71004,190762,-50952,186749,-50694,608456,-174408,-325922,82860,155927,-40146,148239,-40050,585151,-166494,-378755,95190,118726,-28596,107863,-29190,560927,-158298,-434897,107826,81513,-17550,67990,-19308,536237,-150018,-493599,120222,43081,-6366,44237,-17826,510914,-141468,-549000,129348,2274,5868,158010,-82476,477633,-128574,-588604,129396,-47128,24276,1385596,-676056,393274,-87420,-710251,171894,62316,-32544,757182,-384480,354019,-70446],[-326118,82908,152237,-40254,0,0,584777,-166398,-379238,95316,115569,-29214,111781,-29334,559887,-157986,-436014,108180,75105,-16794,69274,-18228,533630,-149100,-496524,121320,33540,-4428,25774,-7536,505909,-139674,-560350,134292,-6284,6432,-14140,624,476183,-129354,-625267,145794,-45062,16440,-41352,3492,441138,-116208,-690310,155532,-73875,22662,-237925,110514,388830,-93348,-780561,176562,-239266,104376,-73806,11736,302278,-51492],[-436251,108234,72986,-18024,0,0,533247,-149022,-497251,121530,31080,-5796,28104,-6660,504843,-139410,-562411,135030,-14588,7620,-18305,4398,474115,-128838,-631521,148338,-58353,19350,-63192,13680,439818,-116568,-701385,159606,-91635,25506,-101358,19440,398313,-100422,-773588,169764,-60525,2394,-170768,45168,339977,-74490,-882210,197172,-697138,333192,-99051,11898,169203,12834],[-562807,135138,-15792,5508,0,0,473726,-128796,-632963,148830,-62308,18156,-63931,16230,438866,-116484,-705313,161058,-109062,30096,-106725,23166,397248,-100764,-779904,171648,-139641,33534,-123982,17364,341113,-77142,-862895,184002,-92622,612,-182924,36276,249765,-33426,-1003716,225576,-405860,151980,45180,-35604,-104763,153270],[-706327,161418,-111396,28044,0,0,396909,-100854,-783576,173016,-159494,39156,-143656,28488,341691,-78318,-867171,184842,-189197,40686,-67403,-23286,259579,-41142,-981963,210438,-78074,-24636,-260412,64080,91612,43872,-1273361,328866,-420465,135378,-2932631,1508226,-667858,452460],[-872371,187014,-204789,44298,0,0,263567,-44106,-988000,211836,-269618,61260,-206044,27804,142298,13224,-1191821,281706,-314202,69696,-20561,-73254,-184273,181938,-1791450,563256,-616777,211422,-1080833,464946,-2259955,1302942],[-1201207,285042,-347011,79482,0,0,27381,65682,-1739511,532494,-492621,135558,-442109,109158,-215769,185598,-3591557,1493070,-755385,256014,-886879,321870,-854006,518388],[-3560586,1475028,-691194,215388,0,0,-271239,199962,-11389936,5678940,-752334,240516,-896188,313860,-372028,234048],[-10555483,5169918,1192101,-724878,0,0,-5,6]],bc := 1,bk := 0,bQ := [-62,60],dQ := 2}
def c11_4 : P11_4.chk 11 = true := by decide +kernel
def P11_5 : PieceF := {inf := false,bx := ⟨25,28,12,0⟩,L := 6291456,w := 61,d := 2,tab := [[0,0,334197,-83916,0,0,616680,-159696,-30371,7620,315675,-78660,311851,-77988,604271,-155940,-59933,14460,296866,-73416,288879,-72036,591341,-151980,-91140,21600,277471,-68052,265033,-65964,577514,-147624,-124037,29004,257812,-62688,240725,-59964,562468,-142608,-158310,36504,239329,-57900,219411,-55476,543428,-135312,-192165,43308,228279,-56196,222541,-61500,479140,-104880,-215986,45336,260277,-72252,404506,-143256,-79598,167784,-163667,14532,615472,-224688,1893062,-783384,103298,101496,498585,-276876,3962794,-1652232,6471876,-2742912,158589,127044,8477384,-3700752,4081877,-1688028,17776932,-7577856,158398,198456,9080499,-3957732,10169447,-4270164,17117147,-7276164,1027421,-95388],[-60056,14496,292701,-72684,0,0,591083,-151908,-91422,21672,272866,-67224,268716,-66528,576649,-147324,-124541,29148,252445,-61644,243758,-60216,560013,-141660,-159309,36828,232033,-56172,218785,-54156,541260,-134784,-194964,44352,213600,-51552,199305,-50652,527520,-129600,-228558,50472,203539,-50196,221480,-64896,512983,-121476,-245311,49044,231991,-63876,611091,-235332,451616,-80880,-158798,3768,506720,-177360,5173814,-2188968,9233,182388,626717,-338028,3140798,-1280328,17387626,-7409784,-1268796,876240,8978394,-3912984,3456701,-1381308,19252986,-8183880,-1615684,1156080,9717094,-4213416,22883123,-9654756,18579868,-7858128,553830,323784],[-124713,29196,247756,-60816,0,0,558644,-141072,-159740,36960,226246,-54984,221610,-54216,533017,-131052,-196138,44760,205175,-49380,195606,-47880,497492,-115872,-232564,52032,187403,-45060,175160,-44016,493120,-114384,-264647,57012,177438,-43272,178337,-49740,494033,-111228,-274335,52452,185427,-46116,302140,-104304,500349,-92700,-173202,2232,213066,-44712,1103972,-437712,1032209,-214908,639991,-344676,-314051,266820,4208943,-1731924,-7164579,3799188,8250944,-3576912,1320968,-380688,27164797,-11521452,-5437197,3184092,9298563,-3981060,4954249,-1846668,20367885,-8545932,-112501,924492],[-196484,44880,198918,-48024,0,0,477571,-106500,-233889,52524,177499,-42276,172168,-41376,359868,-51264,-269610,58968,162566,-38904,153096,-37872,432828,-85536,-297230,61800,155894,-37320,148693,-39180,434035,-80004,-294396,52560,162133,-35868,178251,-48996,138498,83592,-161143,-7836,164267,-14532,222441,-35676,-2608431,1473732,901534,-447240,39204,126432,2569833,-970812,-32454920,15979200,14089477,-5989980,2537268,-764784,8207377,-3311148,-7997257,4844316,10437050,-4343784,3755707,-1110468,10079003,-4013844,6449785,-1605180],[-270738,59400,154256,-36960,0,0,404949,-72828,-302801,63996,142940,-34080,138407,-33828,450414,-91080,-320719,63156,138230,-30264,135483,-33012,471032,-89088,-302982,50040,154089,-25884,156188,-32784,403462,-22872,-193452,8064,185370,72,274078,-47496,-32548,287760,120300,-78624,405592,40992,1445380,-458544,-1763828,1476384,-1831914,1144296,6484883,-2055588,9742375,-3863316,26217811,-10345476,1656425,-352428,3737329,-665436,8679157,-3218844,30750995,-12148692],[-325495,65028,126296,-27600,0,0,484016,-98016,-325866,58968,88001,-1068,113844,-15552,496672,-81120,-280444,40800,85712,26256,74174,28488,531298,-40872,-143219,4164,-41211,156852,-6011,141972,1520229,-353916,180023,-53412,-1418260,1008336,870208,-46272,9089059,-3347652,1016934,-177192,-21337565,11175612,3963827,-1100580,92609045,-38794524,1442985,-176220,-4075615,3377316,3290897,-482028,53344329,-21622428],[-298324,47712,11186,55416,0,0,333819,39996,-217568,31920,-220464,219744,-353373,284796,-303180,436032,-42625,21900,-661939,550884,-1721616,1081296,756630,133560,330813,46692,-492410,758184,-939343,1247844,4287645,-1068444,903673,37284,917188,913632,-6170464,3988416,23884751,-8930580,1737600,-43344,10114492,-2687232,-9429604,5877696,20748794,-7007064],[-117386,50856,-1778606,1070232,0,0,-4441090,2578584,45788,147936,-4485006,2571912,-8634684,4563936,-1478666,1484520,-23621,740364,-1618305,1689372,-30727663,15646548,-3891921,3102876,919225,513492,25519609,-9373548,-34761314,17976264,-7183398,5579208,1836295,463596,34821604,-12830016,-33891421,18023484,-8727400,7024224],[693615,165564,-22904967,11772324,0,0,404878,1348584,4810475,-996468,-16492593,9233532,-142202756,69431424,-21759985,12278604,1067847,1056204,-413517,2797596,-89308672,44639904,-57192350,30029208,-13232,2058000,10626428,-1414896,-63769037,33086940,-46769588,25806192],[1450112,998976,-59995862,30682104,0,0,-74138774,38093928,2534606,1192440,-24268095,15007716,-59609605,31645884,-209357060,103676928,-810733,3425772,-7329827,7807956,-48847679,27387780,-84784756,45209568],[3921346,1523688,15064988,-532608,0,0,-131534916,67676832,245578,4210728,-2481315,6794532,-2518309,7547916,6024053,4203732],[-4654511,7719684,-8008961,9048012,0,0,-13,12]],bc := 1,bk := 0,bQ := [-232,192],dQ := 2}
def c11_5 : P11_5.chk 11 = true := by decide +kernel
def P11_6 : PieceF := {inf := false,bx := ⟨28,31,12,0⟩,L := 1572864,w := 57,d := 2,tab := [[0,0,72216,-16119,0,0,131457,-30186,-6563,1464,68516,-15198,67577,-15036,129188,-29598,-12997,2793,64825,-14304,62835,-13959,126990,-29043,-19751,4164,61152,-13437,57789,-12789,125020,-28569,-26951,5631,57631,-12639,50763,-10755,123880,-28371,-36324,7947,54538,-11991,28519,-1893,127797,-29943,-66287,19095,52703,-11706,-116609,61404,176742,-48231,-344493,136701,56558,-13128,-1024304,462903,709235,-251547,-250997,96765,133481,-42990,1863173,-637593,637743,-221976,147411,-60831,579327,-215577,819434,-232260,1117725,-407070,2029468,-792498,922130,-348027,595790,-151899,1415738,-522528,1899483,-745137,1377620,-523716,699124,-201333,3521160,-1337967],[-13016,2796,63817,-14133,0,0,126952,-29037,-19747,4152,60096,-13266,59023,-13071,124891,-28542,-26630,5478,56580,-12492,53932,-11892,123215,-28176,-33556,6735,53613,-11925,45433,-9147,122168,-27969,-41483,8340,51927,-11826,3052,8628,121490,-27609,-54685,12216,54909,-13419,-415611,189252,117280,-24699,-93821,27618,80044,-23259,-5627012,2423652,97124,-11058,-10977,-5319,248008,-87996,-3503508,1524429,421094,-135501,1042265,-414483,1769421,-676188,-2073063,923229,2390376,-898299,1206975,-480015,1674581,-638250,-476412,273870,2093141,-783960,1357299,-540144,2383969,-911127,442583,-103794,2097163,-785973],[-26562,5445,55508,-12309,0,0,123256,-28209,-32873,6450,52695,-11799,51252,-11421,122549,-28185,-37894,6870,51089,-11697,45762,-9666,123601,-28713,-44422,7824,51536,-12345,23924,-24,128704,-30531,-50286,8577,60222,-16002,-117275,60873,148364,-37401,-52298,8232,100960,-31476,-898489,396111,246465,-73224,61603,-37047,217919,-75138,-939844,417684,815231,-291876,1253251,-499656,1064398,-400431,-477139,234615,2077417,-779457,1278429,-510849,1581044,-597669,2483127,-918189,1931995,-722325,1397029,-558300,4142498,-1586220,2163524,-801825,1961355,-732762],[-36127,6177,50397,-11502,0,0,123819,-28827,-31436,2769,51562,-12063,49841,-10860,128718,-30627,-41631,5103,53909,-13254,42746,-4173,142874,-35655,-38105,2094,70154,-19473,-8175,17460,193445,-54627,-35477,-399,170297,-56490,-167767,85656,438663,-148275,66779,-41190,128585,-34035,-156359,84471,2099760,-789372,1007201,-406347,432990,-146583,198427,-52689,1852861,-691842,1159166,-466332,2287101,-860355,2645658,-1001727,1788895,-665247,1269726,-510390,2333656,-875235,2211937,-836535,1736880,-643347],[-38675,3993,53950,-10227,0,0,139457,-34197,-45857,5271,52606,-10533,37285,16935,164008,-42582,-47707,4260,49918,-9156,21875,12837,231811,-68331,-41988,567,4643,14313,3705,16785,418849,-139386,11428,-20703,-385292,190221,93747,-19143,933770,-335364,346172,-150972,-167714,110499,581741,-208968,1717494,-635994,1131145,-455790,546182,-166263,1236401,-463659,1625023,-598080,1133621,-457980,1152796,-402105,1468122,-555003,1550853,-567585],[-50926,5610,39515,2307,0,0,214859,-61467,-51073,3963,16192,9510,45841,-642,343446,-110475,-42878,-345,-245303,126987,88750,-18579,606593,-210138,-18004,-8853,-2616385,1159464,297074,-100221,811548,-283023,222310,-102495,-924871,451947,1721778,-652734,1348006,-488343,572486,-239316,-33610,83676,1563489,-592650,1635147,-598185,804557,-330801,1172273,-394458,1505092,-571458,1466289,-531738],[-39921,-2007,63577,-7509,0,0,677901,-238878,1110,-19026,55922,7959,161253,-45909,1486575,-549756,127488,-67527,368996,-67731,387955,-134724,1424681,-521169,529837,-223554,910796,-278214,1394433,-525582,1309030,-473430,612888,-256779,563363,-151692,1620567,-614538,1318341,-475254,754675,-313428,827221,-260913,1460486,-554199,1267064,-454236],[118947,-66060,216964,-58872,0,0,1335584,-489813,442493,-191814,394128,-105732,409878,-137412,1257019,-456591,539844,-230184,661100,-201354,795871,-289965,1203691,-433551,643506,-271638,659664,-200709,1041937,-387939,1211360,-434868,777288,-325584,776384,-248433,1134869,-426561,1159984,-414030],[497069,-214647,495558,-158643,0,0,1174503,-423765,588201,-251577,640300,-207228,679237,-237639,1143727,-410700,703644,-298431,713976,-233100,852761,-310281,1264395,-456615,851555,-358836,804972,-268668,973895,-361833,1104636,-394839],[678788,-289446,720858,-248121,0,0,1091781,-390735,808605,-343179,786274,-270804,833284,-299109,1072403,-383883,984965,-416355,865830,-301896,938522,-346812,933155,-332394],[966653,-409731,875878,-314400,0,0,924333,-329724,1192311,-504972,932051,-338667,956158,-355566,640657,-227613],[1498734,-636876,950732,-362112,0,0,-4,3]],bc := 1,bk := 0,bQ := [-46,30],dQ := 2}
def c11_6 : P11_6.chk 11 = true := by decide +kernel
def P11_7 : PieceF := {inf := false,bx := ⟨31,34,12,0⟩,L := 6291456,w := 61,d := 2,tab := [[0,0,254221,-51060,0,0,457565,-94308,-23090,4632,242033,-48372,238426,-47784,450111,-92556,-45903,8892,230142,-45864,222867,-44748,442581,-90756,-69880,13296,219183,-43740,209961,-42804,434712,-88704,-96578,18456,211163,-42684,218460,-48528,427377,-86436,-123864,23760,212065,-44724,432190,-126696,437572,-89472,-152644,30288,241062,-56520,3016799,-1041468,603199,-147036,9644,-30624,373361,-104676,2661986,-918744,1296200,-390768,2544338,-929256,883845,-286308,7740741,-2713860,7885962,-2715912,2687805,-984564,2264821,-775236,7221097,-2533332,6858269,-2352804,10332133,-3688068,5728165,-1999236,10114569,-3557844,8120029,-2798004,11039335,-3944172,10085215,-3538812,13971895,-4923084,10941185,-3793812],[-45951,8892,226324,-45264,0,0,442280,-90672,-69506,13128,215328,-43200,211741,-42708,433201,-88212,-93013,17076,207717,-42372,202257,-42084,419315,-83580,-119361,21924,208682,-44520,211567,-48108,388517,-71556,-158682,32040,231020,-53952,296159,-80412,321027,-43164,-292430,79944,315172,-84720,683403,-218844,438391,-81660,-231302,55752,628816,-196608,1209726,-406584,1026132,-287856,327668,-146112,1725262,-585048,2854285,-989508,2974873,-975540,1587673,-596820,5638750,-1968024,6707278,-2352504,5948236,-2025552,6221512,-2239536,14737441,-5181348,17972956,-6332448,12220334,-4240248,12010063,-4291068,21296263,-7498524,24891741,-8778996,18386114,-6417672],[-91730,16584,204773,-42180,0,0,418253,-83220,-107664,17568,209005,-45588,208535,-46284,382119,-69228,-127268,19968,238365,-57636,254138,-64968,265422,-21960,-198227,43404,323058,-88488,422658,-126072,-194544,162720,-957911,336300,553901,-169908,936700,-307632,224627,15636,-360604,111072,1352559,-453132,2142499,-735276,1729838,-519576,791520,-307008,4126914,-1434312,5774460,-2020320,6001097,-2031684,3780476,-1372416,16069459,-5651724,16589471,-5841420,12157558,-4208808,16757514,-5963112,40828932,-14393088,51544554,-18183384,27046272,-9467424,26026170,-9245736,39899997,-14068260,46962520,-16572000,33560075,-11769756],[-77118,1800,251855,-63420,0,0,273992,-25440,-66740,-6816,377121,-109044,418763,-124620,-108411,128556,19430,-40632,668387,-211884,967594,-318792,-3173228,1328064,166394,-89160,1349419,-453180,2683344,-925920,-214317,219780,982672,-381360,3192304,-1105392,5546936,-1939344,4080812,-1325760,3436416,-1254672,9404224,-3300240,15522550,-5463912,16813288,-5835648,9568867,-3428220,48874151,-17233692,46247754,-16312824,25952136,-9071136,53211922,-18842376,47512056,-16756272,48256644,-17027568,63051768,-22172112,51753822,-18340200,46664690,-16460952,48845088,-17242128,53123849,-18673476],[106271,-73500,900353,-296196,0,0,62511,74484,613468,-257520,1987866,-680904,2741882,-947832,3939,127332,1831677,-690516,3546965,-1232628,8820070,-3095400,2538408,-776592,3727214,-1364568,7383322,-2588808,13662868,-4807920,10470562,-3589464,10141423,-3635724,14592003,-5135868,42373637,-14945460,54412050,-19109304,15489223,-5532636,49497771,-17458956,45793389,-16157844,43305727,-15198060,57951640,-20530992,47682241,-16822164,47403450,-16732728,56843283,-19982844,57788140,-20487360,47441638,-16741848,48462076,-17114448,50294752,-17677200],[2329749,-870084,7149451,-2505756,0,0,2134288,-637968,6859968,-2475216,9497045,-3336756,33453440,-11792976,5847124,-1957872,9096927,-3271932,20187680,-7112832,25211503,-8888268,12846155,-4437276,12742202,-4567416,20317941,-7162308,30408583,-10727724,32197831,-11275500,17970570,-6423768,32364022,-11418024,34842855,-12299148,36264414,-12717864,34539282,-12285144,40141819,-14168028,45296482,-15996504,40865259,-14347836,52078626,-18492264,44303657,-15642708,46018381,-16260996,41249555,-14488908],[27672654,-9829944,21190002,-7468200,0,0,9945477,-3413556,20675666,-7370088,21693861,-7649892,23781426,-8388072,17911112,-6232704,20704140,-7391376,23543917,-8307300,28849073,-10182948,48017733,-16865460,24087610,-8599080,30096580,-10625232,32533174,-11490888,39697565,-13935156,35280466,-12566136,43533735,-15373980,37771620,-13349232,38404690,-13484568,46915632,-16693488,45123080,-15942480,41801178,-14783400,37730992,-13252224],[23807390,-8487672,25001772,-8823744,0,0,22110293,-7721556,29787065,-10612212,26976658,-9526440,35491462,-12533592,33014408,-11576256,32464976,-11574240,31880089,-11263764,35535307,-12558396,34486366,-12101592,52030553,-18500676,39955016,-14121888,38758995,-13707900,36350653,-12765252,55432798,-19728264,44951123,-15895500,42605958,-15080904,35342069,-12415092],[33316898,-11875560,32977169,-11653476,0,0,32207984,-11297472,38088293,-13580916,38366880,-13564512,36360923,-12859260,32560784,-11427792,49825735,-17750604,42023665,-14866212,40308784,-14267568,33181416,-11652912,59565641,-21224004,47188341,-16703748,45072967,-15969324,32678751,-11482380],[44423495,-15844380,40371915,-14286780,0,0,31934902,-11213112,54822394,-19550712,45142045,-15986100,44298558,-15692472,31454844,-11050848,67534900,-24087504,51375489,-18208548,49916283,-17703756,29423676,-10343232],[65602756,-23405952,50070052,-17753232,0,0,29002598,-10194936,81994199,-29265180,57732874,-20494488,57042412,-20257392,21922316,-7710576],[105547139,-37695228,65923350,-23457096,0,0,-19,12]],bc := 1,bk := 0,bQ := [-462,216],dQ := 2}
def c11_7 : P11_7.chk 11 = true := by decide +kernel
def P11_8 : PieceF := {inf := false,bx := ⟨34,37,12,0⟩,L := 3145728,w := 59,d := 2,tab := [[0,0,113186,-20616,0,0,201739,-37614,-10284,1872,107262,-19332,104284,-18624,197475,-36558,-20751,3690,101327,-18078,86774,-13668,192161,-35142,-31800,5580,95421,-16866,77361,-11646,188821,-34410,-43687,7626,89659,-15726,71700,-10980,189740,-35088,-58242,10512,84497,-14766,82691,-15774,207611,-41262,-88756,19164,81869,-14442,269551,-77430,301018,-71868,-229844,67992,93375,-17874,2798024,-897252,678347,-194298,-983924,337524,230232,-59328,2422363,-769854,1188689,-359178,-1962622,689772,1628040,-507744,7432723,-2384310,3149286,-993708,-2928257,1040982,6104847,-1953918,6628612,-2109504,8090887,-2594622,-3861369,1381086,5968310,-1904136,5780916,-1818612,7411056,-2372328],[-20871,3726,93964,-15852,0,0,191337,-34866,-32062,5664,88942,-14988,32532,4536,183261,-32490,-43138,7428,84210,-14256,49062,-2664,182660,-32712,-55573,9534,79676,-13596,55130,-6180,190844,-35808,-74347,13854,76447,-13278,71338,-12828,238930,-51816,-142538,36240,78250,-14124,185394,-50616,490636,-133716,-639899,213414,103512,-20448,885585,-275130,1660973,-513042,-4323264,1526940,392430,-104832,1359573,-410958,2488651,-779862,-6257212,2222832,5696908,-1815780,7665148,-2435196,8355715,-2680410,-7311797,2605974,4998491,-1581918,6796581,-2133918,7463814,-2388888,-7801119,2789874,5946456,-1884636,5632733,-1739382,6909404,-2207328],[-42791,7314,63268,-7284,0,0,180217,-31890,-50093,7710,69403,-10434,58564,-7032,182672,-33144,-63212,9924,69818,-11544,59453,-8718,200785,-39486,-87788,16332,71776,-12936,85927,-18606,301581,-72594,-220364,62592,84662,-16980,318126,-94212,937061,-278898,-1715791,596910,120022,-24060,2642857,-841998,5848548,-1871244,-21678472,7669560,97815,5994,2487951,-748710,4441922,-1412304,-16248287,5769222,3238682,-1003272,4495910,-1377492,6824377,-2182350,-13014125,4639326,3214065,-991674,8039363,-2513274,6659461,-2126874,-10804003,3872514,8884280,-2830164,5550135,-1697058,6474229,-2065638],[-26698,-2004,64797,-10206,0,0,188744,-35592,-56621,5514,67046,-11976,64525,-11514,213019,-43950,-76009,10110,77346,-16128,86948,-20112,316767,-78030,-56447,5838,124706,-31452,215220,-62208,800527,-235146,-561041,194910,328050,-94248,774165,-239850,3269288,-1035420,-1428669,628974,1687439,-522978,1007483,-296538,3201178,-1011540,-4630017,1725714,1929825,-591966,1334389,-384438,3861532,-1223580,-5652498,2076804,2392739,-736422,2106780,-620784,7389798,-2366100,-5701778,2095476,3771501,-1181358,2649141,-786474,6092848,-1944372],[-70673,7710,70812,-14652,0,0,243467,-54330,-85426,10524,94310,-23172,97285,-24654,345464,-87864,-99703,15726,176787,-50130,191741,-56130,689759,-199806,-280734,86508,426317,-129210,433184,-132936,1770073,-550002,-679819,267330,1025481,-317214,692305,-209010,2639647,-831018,-1621225,616278,1718660,-535236,931915,-276438,3237290,-1023432,-1508962,609168,2968996,-935616,1554577,-468606,3887278,-1232904,-1578614,648852,3216739,-1013214,3906569,-1223466,4182862,-1327872],[-94930,11208,151983,-43434,0,0,471676,-129288,-100233,12186,350046,-108180,310534,-96060,865141,-257250,-150005,33594,962434,-305940,576989,-182382,2544748,-802020,-269463,92754,1401929,-445182,1111968,-352836,2356847,-740598,-261266,114072,3048513,-974970,1406327,-443346,2534332,-797340,3618830,-1123584,3112292,-991968,2814336,-894636,2868451,-904854,2166356,-637512,3248405,-1033926,3063855,-970974,3960225,-1258362],[-66045,-1278,869031,-278154,0,0,1102256,-334608,-486,-21420,3647235,-1179198,1242145,-400098,1814976,-565992,70159,-36246,2522945,-813102,3242472,-1048356,2043014,-639852,509221,-166854,2763191,-888738,2558292,-824832,2223048,-697896,1965243,-627354,3232287,-1038762,2685558,-864144,2572805,-810942,2340211,-739938,3352405,-1076646,2872083,-923238,2945756,-931704],[142651,-70878,2506824,-811332,0,0,1850023,-577830,361437,-140670,2514995,-814002,2727180,-884052,1964474,-615192,954756,-329184,2745829,-888258,2669889,-866178,2150566,-675624,2536782,-837900,3227568,-1044000,2807267,-911454,2950148,-935016,2838238,-933096,3501529,-1133310,2995603,-974082,2801499,-887094],[896449,-319242,2667703,-866442,0,0,1999987,-627330,2418844,-815484,3089995,-1004538,2861469,-932022,2126029,-668730,2867085,-963018,3885295,-1263846,3021668,-987180,2450464,-774552,3378444,-1133100,3896594,-1270140,3270411,-1072530,2504613,-793098],[2810972,-951396,3183620,-1039740,0,0,2168941,-683706,3368972,-1141296,3790499,-1240422,3387131,-1111722,2277544,-720264,4125375,-1399014,4176042,-1371528,3727633,-1230906,2225720,-705660],[4126107,-1403946,3983516,-1312764,0,0,2147925,-680814,5272426,-1799652,4606439,-1527018,4428005,-1472190,1682369,-534606],[7143844,-2449668,5281282,-1773588,0,0,-11,6]],bc := 1,bk := 0,bQ := [-124,48],dQ := 2}
def c11_8 : P11_8.chk 11 = true := by decide +kernel
def P11_9 : PieceF := {inf := true,bx := ⟨0,1,3,0⟩,L := 9070970929152,w := 63,d := 3,tab := [[0,0,0,377957122048,167316516213,82503174303,0,0,0,621445266321,339648858252,288106573755,-34359738368,-15224336292,-7500288642,366550245765,152333921058,66110094303,358146851667,150528589530,74908592418,614085226128,348178519788,237338371545,-71719136049,-31520802621,-14281229721,354656241192,136960330551,46811269923,336279872247,136223952513,60803455812,607949105808,343827868593,210641980329,-112503145326,-47589434409,-22593128580,342264473298,120556916535,26930035209,312451409985,121489359486,46179429714,602511716235,330687677100,200525119773,-157178914629,-64075000506,-28590786444,329377246770,101942708406,14130544494,286347777309,106268762061,31810409466,596389876236,322135458645,179583100191,-206296630353,-81098612496,-31721527728,316012550436,84390580791,-15782580198,257610962103,90551442828,18101781753,590233734321,313693569420,154463896158,-260594475735,-98489390142,-31391876538,302206048221,64739434947,-45573761013,225803616192,74380865031,5410754217,584125141182,304671874287,126820843512,-320990584101,-115948729050,-26940467994,288024937068,42706176018,-76038959964,190384108959,57863491719,-5895946815,578125767879,294925167504,96772711992,-388640111673,-132998283165,-17613182763,273587501319,17805020442,-107748800841,150672641658,41193047841,-15414580434,572356168560,284279303484,64084158864,-465017504160,-148888178604,-2556813600,259093869837,-10700825355,-141215939271,105803388702,24694150503,-22692147918,567012044412,272485921950,28273587408,-552040643550,-162417611103,19116159282,244876524123,-43913543619,-176992643091,54654790146,8898723471,-27235686654,562399386120,259164859008,-11393732922,-652296914049,-171354673908,47697658635,231485875896,-83495139453,-215803686879,-4257851763,-5295862737,-28609136358,558996885843,243708114705,-55983007542],[-71719136049,-31663424001,-16348807926,345294318831,136422028842,53516900415,0,0,0,608643582459,334252725840,230304084681,-112503145326,-48455379951,-23388388947,331943917503,120715862718,31864292823,322011885558,120863784756,39020382753,602151193809,327657260007,206684244030,-157164545868,-65764043532,-28581632409,317979500421,103647330468,9665287236,296484607716,104869525167,24501271179,595456288251,320707043877,181769811300,-206255031609,-83866982826,-30617715447,303371955711,85047158394,-12661023177,268377590250,88272835299,10630781931,588745139301,312622091628,156134503866,-260520728457,-102576310122,-28935276843,288110523228,64973576283,-37779706536,237267013533,71054237232,-2165506893,581989516977,303670231656,128921838408,-320881797654,-121636266972,-22808913435,272205529431,42844048005,-64595199702,202624485327,53264807046,-13474731930,575206226727,293907868551,99748581405,-388493980479,-140643242652,-11369525079,255700392222,18102646947,-92879010444,163785547035,35031450333,-22836119064,568466705895,283250880264,68270753661,-464831951463,-158954635884,6405258090,238693054215,-9950535441,-122721817086,119903189439,16590715053,-29715374964,561903144858,271520087883,34025906541,-551811027141,-175539803670,31680931425,221372493111,-42290351895,-154403569980,69879809076,-1647560673,-33496242549,555733377969,258421881531,-3645477165,-651981712371,-188644172244,65562876555,204081762291,-80340983085,-188418308859,12264572925,-18980887002,-33512786043,550308408870,243483694542,-45693376806,-768970050882,-194188732155,106862819679,187429178244,-126192143847,-225821379069,-54916426290,-34111416141,-29318009655,546197552307,225924367053,-93511550451],[-157222453806,-65702189982,-29859283608,307014726513,104118092331,16766750088,0,0,0,595138819902,320238504234,182709109968,-206253887928,-85016850006,-30559485825,291229962804,85742415363,-5791201911,279572511636,86737228776,2507898756,587998153842,312092391600,157114031943,-260481868581,-104932200285,-27671205111,274594367784,65633251893,-28927833198,249199490496,68571665250,-10608719220,580708244424,303075006498,130265123670,-320809438323,-125385616356,-20150879001,257064936777,43535941383,-53251621500,215380692978,49630311852,-22161603222,573263291370,293230465737,101780342268,-388387709061,-146082561537,-6960282846,238616452173,18979534728,-78725774226,177468415542,29979145977,-31651264062,565696709952,282506667465,71293038465,-464690085156,-166488050553,13088934705,219253668051,-8662471950,-105348577257,134636397786,9772999368,-38479761969,558086973345,270768090615,38369940741,-551630890965,-185714307306,41390520237,199035244221,-40249052283,-133233337809,85813331472,-10688220114,-41938678584,550575725733,257785426932,2424965103,-651748983666,-202282093200,79511824128,178116825513,-76984911927,-162730804665,29583246825,-30860809386,-41213194770,543403110624,243194317245,-37385823816,-768526305360,-213450413781,128622697599,156829274514,-120623545086,-194628990105,-35970608124,-49757469168,-35476081311,536971912455,226398849138,-82301615253,-907350576858,-210422932236,181611824823,135821455209,-173493203400,-231529985610,-113552069697,-65313347055,-24595414041,531965517468,206374390662,-134176699998],[-260469808599,-105701508462,-27284617173,261632626431,66801351078,-19677778527,0,0,0,580281165255,302877596406,130726782549,-320773306326,-127247626803,-18850530930,242569015821,44849311782,-42247985208,228684940737,46854846819,-31813995081,572292840009,292892104032,102810647214,-388323195678,-149337583857,-4334816970,222291733917,20521788573,-65409641220,191756141610,25936772301,-41758239204,564037969902,282056479386,73119037332,-464594244906,-171502336500,17526515325,200719759779,-6718078125,-89192178867,150042173721,4136162118,-48898002153,555550206915,270254084397,41279270934,-551501206080,-192966043182,48294141819,177793020933,-37619608092,-113611028883,102500440482,-18346717587,-52461503886,546906093624,257300844504,6781145844,-651579959547,-212438460201,89843758719,153497509803,-73231112328,-138796211037,47752684353,-41099260422,-51558361437,538250507817,242912188266,-31106343543,-768274819323,-227700099561,144251019264,127914050451,-114913753548,-165600977091,-16065005715,-63340043217,-45206352807,529843112304,226644398376,-73491716133,-906470201439,-234298801407,212454652245,101313115233,-164633229849,-195903064170,-91547276370,-83567244024,-32575207005,522144626223,207735579249,-122011378269,-1074599218605,-211411239468,267344111364,74331918276,-226128225807,-231234320031,-182525078406,-98441287857,-14014167915,515983175037,184738583205,-178966544295],[-388301566950,-150421159515,-3462998121,206684744310,22813017447,-53048604774,0,0,0,563485597587,281905826466,73729793973,-464545957194,-174007001223,19739726655,183038877450,-4006644279,-74341444617,166161783744,-422862759,-60881406597,554284021137,269993405649,42737658744,-551423067261,-197310130875,52422386841,157578882813,-34247781480,-95645001540,119989072665,-24740654862,-64985840700,544710055923,256999111182,9400133127,-651469261872,-219179118510,96676334403,130136981667,-68816824758,-116910830454,66829854729,-49864040556,-64385848362,534827939184,242697634146,-26909829936,-768119310915,-237676654842,155055836694,100646569551,-109438873962,-137629160295,4876393566,-75128108286,-58194472050,524779901712,226724680281,-67097301216,-906166973481,-249377372772,230365561635,68852535807,-156163787175,-162166034877,-68382904557,-99398852883,-45163436307,514831117845,208585141611,-112714694895,-1072599909744,-247511534556,324068762226,34983924261,-213175444581,-189150132897,-156557612541,-120860699553,-23012271414,505506010185,187213792194,-165755978586,-1279407032772,-204559923315,403565896107,-442826274,-285840836754,-219895179768,-265163030352,-134705035806,8180197047,497820013779,160456626759,-228969222933],[-551396986371,-198756844506,53795859843,138330354855,-29997620730,-79411978668,0,0,0,543978998145,256896863487,10273550397,-651414862296,-222537456339,100070448654,107954599929,-63542113239,-97218428175,86875470198,-57278657667,-79680029649,533120391507,242585574726,-24817865457,-768034616052,-243588856962,161407016166,74748321252,-102495041187,-113646683139,26949986910,-85568817147,-73753037985,521748843561,226779295248,-63311658498,-906031904778,-258897011505,241335616962,38369518935,-148623881373,-128481000516,-43922431575,-113461448661,-61386554328,509982699204,209050113789,-106397035734,-1072276450773,-263066186526,343878648399,-1879842756,-201237218259,-148564468767,-129188241303,-139944603777,-39205185888,498076243302,188784399540,-156098484630,-1277108540499,-245580720396,471861770490,-45999385641,-267164393859,-169016334861,-234045514593,-162364702071,-3515146371,486614471970,164441998479,-214799529945,-1537936808760,-173041911636,596025238743,-93864753675,-354683313270,-189357347421,-366747334866,-174019492020,47684963898,476854696428,132581753469,-285332379255],[-768009290169,-245535596163,163480241166,50170270755,-94218399132,-93108127959,0,0,0,520737051648,226822572372,-62107018347,-905982057090,-263514438099,246559819275,9250775259,-136835636355,-105242816547,-18095020053,-125700834963,-81775885488,507550365630,209400073509,-103499241021,-1072175363787,-271649906583,354372052023,-36654833061,-187507526217,-114824332260,-100198671738,-156900848643,-60622676334,493625026950,189782633766,-150485663361,-1276794384393,-261132361644,493007093667,-88643103747,-248240497890,-124156868418,-201120953022,-185940010377,-25274411943,479181226722,167032381197,-205389531501,-1535873115810,-214380510762,667304106810,-147745448433,-325946430711,-130364260554,-328673652516,-208791301356,30700416516,464832515664,138846372951,-270871080546,-1876004057202,-92569749822,867986728422,-214893509391,-434544422268,-126311500062,-495911863887,-215931361965,115491757821,452140172847,99258949350,-348344097222],[-1072150883925,-274436156115,357730786512,-69429250704,-172316287011,-86596483743,0,0,0,492138322995,190161576495,-148719015060,-1276708654254,-268311207879,502442308335,-128622435843,-228208482645,-86252626581,-166061605017,-207488602662,-53466772194,475469003427,168368006070,-200816069454,-1535519057523,-229861279362,690091431117,-197898027492,-297404120046,-79338379494,-288098004876,-239428161192,1255531035,457650794997,142554223878,-262248407619,-1874937337647,-125994251460,925157651979,-280242507666,-389498850906,-58704590241,-447963789669,-261456029373,89406165123,439245825249,108870837933,-334752507441,-2339093717202,89071430448,1254074312634,-379611053349,-529243490457,3603687978,-667985407650,-259228879899,237109159683,422167486455,56124155109,-413607017472],[-1535405623587,-234964085862,697561081107,-244598755137,-268668898740,-35682301380,0,0,0,455260909125,143792688567,-259405025814,-1874181457500,-144442619112,956968807344,-340560580602,-346598135466,476706120,-396323415774,-304383073137,50222834574,432828481833,113586527340,-327902067603,-2338119820245,57487631058,1308561823140,-461551547028,-456641272890,79688713929,-604992753915,-324705568770,200059670151,408441369006,70808097723,-403588906281,-3014702168412,502310470002,1781964711153,-620704683753,-647302584060,304045256295,-913479720615,-303312561519,492370089651,384259416750,-6033144150,-464303892954],[-2337727882413,46474385364,1327583761977,-536413449264,-389552103765,146447901039,0,0,0,403886393493,75617326653,-400152556716,-3013957418274,474739875918,1830932902821,-728565871737,-521290190916,377362152024,-825686507316,-409069880934,443743423893,370070932209,16598159226,-464493513759,-4103567458056,1582901882595,2290974764298,-1018410412305,-821801426424,1188453333705,-1306064651364,-340804449711,1156910538135,332822237055,-99774863859,-465224217447],[-4103139226725,1563439808700,2327530235547,-1171507041408,-567960151869,1184186929398,0,0,0,319961489430,-66449732316,-489702856302,-6191026579122,5348609516613,739962366627,-1847235440457,-308678438145,2077485124770,-2093635524519,324454475532,1636914996750,252108506661,-332135526294,-21696345330],[-12106129638636,26720182985925,-24707169068901,-5280172134633,12383826545937,-13678250096379,0,0,0,1221,3663,11022]],bc := 0,bk := 2,bQ := [302365998,1518],dQ := 2 ,md := 2}
def c11_9 : P11_9.chk 11 = true := by decide +kernel
def P11 : List PieceF := [P11_0,P11_1,P11_2,P11_3,P11_4,P11_5,P11_6,P11_7,P11_8,P11_9]
def c11 : chkNF 11 P11 = true := chkNF_of (by decide +kernel)
  (by simp only [P11, List.all_cons, List.all_nil, c11_0, c11_1, c11_2, c11_3, c11_4, c11_5, c11_6, c11_7, c11_8, c11_9, Bool.and_true])
def uall : chkAllU 12 F0 F1 [F2,F3,F4,F5,F6,F7,F8,F9,F10,F11,F12,F13,F14,F15,F16,F17,F18,F19,F20,F21] F22 = true := by
  simp only [chkAllU, chainU, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, Bool.and_true]
  decide +kernel
end EllData
end
namespace PC
open Finset BdMoran EllGraph
theorem suppress_of_certAt {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 1 < r) (hc : CertAt n r)
    {x : Finset (LV n) → ℝ} (hx : (G n).IsFixation r x) :
    (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  obtain ⟨Pc, h0, h1, hres, hneg⟩ := hc
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply suppression_of_lumped_cert hn hr hx (fun a b c d => ((n : ℝ) - 1) * Pc a b c d)
  · simp only [h0, mul_zero]
  · exact mul_nonneg hn1.le h1
  · intro cA cB hA hB hcA hcB hhA hhB h0' h1'
    exact lumped_of_resChain hn (by linarith) Pc cA cB hA hB hcA hcB hhA hhB (hres cA cB hA hB hcA hcB hhA hhB h0' h1')
  · have := mul_neg_of_pos_of_neg hn1 hneg
    linarith
end PC

namespace EllGraph
open Finset BdMoran

theorem ell_graph_suppressor (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 1 < r)
    (x : Finset (LV n) → ℝ) (hx : (G n).IsFixation r x) :
    (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  by_cases hsmall : n ≤ 11
  · interval_cases n
    · exact PC.suppress_of_chkNF 2 EllData.P2 EllData.c2 r hr hx
    · exact PC.suppress_of_chkNF 3 EllData.P3 EllData.c3 r hr hx
    · exact PC.suppress_of_chkNF 4 EllData.P4 EllData.c4 r hr hx
    · exact PC.suppress_of_chkNF 5 EllData.P5 EllData.c5 r hr hx
    · exact PC.suppress_of_chkNF 6 EllData.P6 EllData.c6 r hr hx
    · exact PC.suppress_of_chkNF 7 EllData.P7 EllData.c7 r hr hx
    · exact PC.suppress_of_chkNF 8 EllData.P8 EllData.c8 r hr hx
    · exact PC.suppress_of_chkNF 9 EllData.P9 EllData.c9 r hr hx
    · exact PC.suppress_of_chkNF 10 EllData.P10 EllData.c10 r hr hx
    · exact PC.suppress_of_chkNF 11 EllData.P11 EllData.c11 r hr hx
  · push_neg at hsmall
    exact PC.suppress_of_certAt hn hr (PC.unif_sound 12 (by norm_num) _ _ _ _ EllData.uall n hsmall r hr) hx

lemma gen_add (n : ℕ) (r : ℝ) (f g : Finset (LV n) → ℝ) (S : Finset (LV n)) :
    (G n).gen r (f + g) S = (G n).gen r f S + (G n).gen r g S := by
  simp only [FGraph.gen, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _; ring

lemma gen_smul (n : ℕ) (r c : ℝ) (f : Finset (LV n) → ℝ) (S : Finset (LV n)) :
    (G n).gen r (c • f) S = c * (G n).gen r f S := by
  simp only [FGraph.gen, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _; ring

noncomputable def bvOp (n : ℕ) (r : ℝ) : (Finset (LV n) → ℝ) →ₗ[ℝ] (Finset (LV n) → ℝ) where
  toFun x S := if S = ∅ then x ∅ else if S = univ then x univ else (G n).gen r x S
  map_add' f g := by
    funext S; simp only [Pi.add_apply]; split_ifs <;> simp [gen_add]
  map_smul' c f := by
    funext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [gen_smul]

theorem fixation_exists_unique (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 < r) :
    ∃! x : Finset (LV n) → ℝ, (G n).IsFixation r x := by
  have hconn := fun S h1 h2 => connected (n := n) S h1 h2
  have hinj : Function.Injective (bvOp n r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hb : ∀ S : Finset (LV n), S ≠ ∅ → S ≠ univ → (G n).gen r x S = 0 := by
      intro S h0 h1; have := congrFun hx S; simp [bvOp, h0, h1] at this; exact this
    have h0 : x ∅ = 0 := by have := congrFun hx ∅; simpa [bvOp] using this
    have h1 : x univ = 0 := by
      have := congrFun hx univ
      have hne : (univ : Finset (LV n)) ≠ ∅ := Finset.univ_nonempty.ne_empty
      simpa [bvOp, hne] using this
    funext S
    have a := (G n).min_principle hr hconn x (fun T h h' => (hb T h h').le) h0.ge h1.ge S
    have b := (G n).min_principle hr hconn (-x) (fun T h h' => by
      rw [show -x = (-1 : ℝ) • x by funext; simp, gen_smul, hb T h h']; simp)
      (by simp [h0]) (by simp [h1]) S
    simp at b; simp; linarith
  have hsurj := (LinearMap.injective_iff_surjective (f := bvOp n r)).mp hinj
  obtain ⟨x, hx⟩ := hsurj (fun S => if S = univ then 1 else 0)
  have hne : (univ : Finset (LV n)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  have hfix : (G n).IsFixation r x := by
    refine ⟨?_, ?_, ?_⟩
    · have := congrFun hx ∅; simpa [bvOp, hne.symm] using this
    · have := congrFun hx univ; simpa [bvOp, hne] using this
    · intro S h0 h1; have := congrFun hx S; simpa [bvOp, h0, h1] using this
  exact ⟨x, hfix, fun y hy => (G n).fixation_unique hr hconn hy hfix⟩

theorem ell_graphs_are_suppressors (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 1 < r) :
    ∃! x : Finset (LV n) → ℝ, (G n).IsFixation r x ∧
      (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  obtain ⟨x, hx, huniq⟩ := fixation_exists_unique n hn r (by linarith)
  exact ⟨x, ⟨hx, ell_graph_suppressor n hn r hr x hx⟩, fun y hy => huniq y hy.1⟩

end EllGraph

theorem Bio.ell_graph_suppressors_moran_bd.proof : type_of% @Bio.ell_graph_suppressors_moran_bd.statement := by
  intro n hn r hr
  have hn1 : 1 ≤ n := by omega
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨x, ⟨hx, hlt⟩, hu⟩ := EllGraph.ell_graphs_are_suppressors n hn r hr
  refine ⟨x, ⟨(EllBridge.fix_iff hn1 hr0 x).2 hx, hlt⟩, fun y hy => hu y ⟨(EllBridge.fix_iff hn1 hr0 y).1 hy.1, hy.2⟩⟩
