import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Birth–death Moran process on a finite graph: model, temperature identity, comparison principle

Population structure: a finite vertex type `V` with a symmetric, irreflexive adjacency `adj`.
State = set `S : Finset V` of mutant vertices.  Birth–death updating with mutant fitness `r`:
a vertex `u` reproduces at rate proportional to its fitness and its offspring replaces a uniformly
chosen neighbour.  Up to a positive constant time change (which does not affect fixation
probabilities), vertex `v` changes type at rate
* `Σ_{u ∉ S, u ~ v} 1/d_u`        if `v ∈ S`  (a resident neighbour reproduces onto it),
* `r · Σ_{u ∈ S, u ~ v} 1/d_u`    if `v ∉ S`  (a mutant neighbour reproduces onto it).
-/

open Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BdMoran

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A finite graph given by a decidable symmetric irreflexive adjacency relation. -/
structure FGraph (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → Prop
  dec : DecidableRel adj
  symm : ∀ u v, adj u v → adj v u
  irrefl : ∀ v, ¬ adj v v

attribute [instance] FGraph.dec

namespace FGraph
variable (G : FGraph V)

/-- degree -/
def deg (v : V) : ℕ := (univ.filter (G.adj v)).card

/-- `1/d_u` -/
def invd (u : V) : K := ((G.deg u : ℕ) : K)⁻¹

/-- temperature of `v`: `Σ_{u ~ v} 1/d_u` -/
def temp (v : V) : K := ∑ u, if G.adj v u then G.invd u else 0

/-- rate at which vertex `v` changes type in state `S` -/
def rate (r : K) (S : Finset V) (v : V) : K :=
  if v ∈ S then ∑ u, (if G.adj v u ∧ u ∉ S then G.invd u else 0)
  else r * ∑ u, (if G.adj v u ∧ u ∈ S then G.invd u else 0)

/-- the state after vertex `v` changes type -/
def flip (S : Finset V) (v : V) : Finset V := if v ∈ S then S.erase v else insert v S

/-- generator of the Birth–death process -/
def gen (r : K) (f : Finset V → K) (S : Finset V) : K :=
  ∑ v, G.rate r S v * (f (flip S v) - f S)

/-- the Moran potential `r^{-|S|}` -/
def mpot (r : K) (S : Finset V) : K := (r⁻¹) ^ S.card

lemma rate_nonneg {r : K} (hr : 0 ≤ r) (S : Finset V) (v : V) : 0 ≤ G.rate r S v := by
  unfold rate
  have hi : ∀ u, (0:K) ≤ G.invd u := fun u => by unfold invd; positivity
  split_ifs
  · exact sum_nonneg fun u _ => by split_ifs <;> simp [hi]
  · exact mul_nonneg hr (sum_nonneg fun u _ => by split_ifs <;> simp [hi])


lemma mpot_flip {r : K} (hr : r ≠ 0) (S : Finset V) (v : V) :
    mpot r (flip S v) = mpot r S * (if v ∈ S then r else r⁻¹) := by
  unfold mpot flip
  by_cases hv : v ∈ S
  · simp only [hv, if_true]
    have hc : (S.erase v).card + 1 = S.card := card_erase_add_one hv
    rw [← hc, pow_succ, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  · simp only [hv, if_false, card_insert_of_notMem hv, pow_succ]

lemma deg_cast (u : V) : ((G.deg u : ℕ) : K) = ∑ v, if G.adj u v then (1:K) else 0 := by
  unfold deg; rw [sum_boole]

/-- Key combinatorial identity behind the temperature formula. -/
lemma flux_identity (hdeg : ∀ u, G.deg u ≠ 0) (S : Finset V) :
    (∑ v, ∑ u, (if v ∈ S ∧ G.adj v u ∧ u ∉ S then G.invd u else (0:K)))
      - (∑ v, ∑ u, (if v ∉ S ∧ G.adj v u ∧ u ∈ S then G.invd u else (0:K)))
      = (∑ v ∈ S, G.temp v) - (S.card : K) := by
  classical
  -- Σ_{v∈S} T_v = A + C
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
  -- |S| = C' + B'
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

/-- **Temperature identity** (any graph): the Moran potential has drift
`L r^{-|S|} = -(r-1) r^{-|S|} Σ_{v ∈ S} (1 - T_v)`. -/
theorem gen_mpot (hdeg : ∀ u, G.deg u ≠ 0) {r : K} (hr : r ≠ 0) (S : Finset V) :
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

/-- the generator is affine-linear -/
lemma gen_affine (r a b c : K) (f g : Finset V → K) (S : Finset V) :
    G.gen r (fun T => a * f T + b * g T + c) S = a * G.gen r f S + b * G.gen r g S := by
  unfold gen; rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro v _; ring

lemma mpot_empty (r : K) : mpot r (∅ : Finset V) = 1 := by simp [mpot]

lemma mpot_pos {r : K} (hr : 0 < r) (S : Finset V) : 0 < mpot r S := by unfold mpot; positivity

/-- **Minimum principle.** On a connected graph with `r > 0`, a function that is superharmonic
(`L f ≤ 0`) at every transient state and nonnegative at the two absorbing states is nonnegative. -/
theorem min_principle {r : K} (hr : 0 < r)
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
  -- each term of gen f S0 is nonnegative
  have hterm : ∀ w, 0 ≤ G.rate r S0 w * (f (flip S0 w) - f S0) := fun w =>
    mul_nonneg (G.rate_nonneg hr.le S0 w) (by rw [hfS0]; linarith [hSm (flip S0 w) (mem_univ _)])
  have hsum : G.gen r f S0 = 0 := le_antisymm (hsup S0 hne hnu) (sum_nonneg fun w _ => hterm w)
  have hzero : G.rate r S0 v * (f (flip S0 v) - f S0) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun w _ => hterm w)).mp hsum v (mem_univ _)
  -- the rate of v is positive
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

/-- A **harmonic** (fixation-probability) function: `0` at extinction, `1` at fixation, and
`L x = 0` at every transient state.  (The fixation probability of the process is such a function,
and by `min_principle` it is the unique one.) -/
def IsFixation (r : K) (x : Finset V → K) : Prop :=
  x ∅ = 0 ∧ x univ = 1 ∧ ∀ S : Finset V, S ≠ ∅ → S ≠ univ → G.gen r x S = 0

/-- Uniqueness of the fixation function. -/
theorem fixation_unique {r : K} (hr : 0 < r)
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

/-- **Comparison theorem (certificate ⇒ bound).**  If `ψ` satisfies `ψ ∅ = 0`, `ψ univ ≥ 0` and the
supersolution inequality `L ψ ≤ - r^{-|S|} Σ_{v∈S} (1 - T_v)` at every transient state, then for every
state `(1 - r^{-N}) x S ≤ (r-1) ψ S - r^{-|S|} + 1`. -/
theorem certificate_bound (hdeg : ∀ u, G.deg u ≠ 0)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ v ∉ S, ∃ u ∈ S, G.adj v u)
    {r : K} (hr : 1 < r) {x : Finset V → K} (hx : G.IsFixation r x) (ψ : Finset V → K)
    (hψ0 : ψ ∅ = 0) (hψ1 : 0 ≤ ψ univ)
    (hcert : ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      G.gen r ψ S ≤ -(mpot r S) * ∑ v ∈ S, (1 - G.temp v)) (S : Finset V) :
    (1 - mpot r (univ : Finset V)) * x S ≤ (r - 1) * ψ S - mpot r S + 1 := by
  have hr0 : (0:K) < r := by linarith
  set c := 1 - mpot r (univ : Finset V)
  -- f = (r-1) ψ - mpot - c x + 1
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

/-- Fixation probability of the Moran process on the complete graph: `Φ₀(r) = (1 - r⁻¹)/(1 - r^{-N})`. -/
def phi0 (r : K) (N : ℕ) : K := (1 - r⁻¹) / (1 - r⁻¹ ^ N)

/-- **Suppression from a certificate.**  Under the hypotheses of `certificate_bound`, if moreover
`Σ_v ψ {v} < 0`, then the uniformly-initialised fixation probability is strictly below `Φ₀(r)`. -/
theorem suppression_of_certificate (hdeg : ∀ u, G.deg u ≠ 0)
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
