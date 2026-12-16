import EllFormal.Ell
import Statements.«ell-graph-suppressors-moran-bd»

open Finset BdMoran EllGraph

namespace EllBridge

open Bio.ell_graph_suppressors_moran_bd

variable {n : ℕ}

lemma sdiv {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) : (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma adj_iff (u v : LV n) : (G n).adj u v ↔ Adj u v := by
  cases u <;> cases v <;> simp [Adj]

lemma deg_eq (v : LV n) : deg v = (G n).deg v := by
  unfold deg FGraph.deg
  congr 1
  ext u
  simp [adj_iff]

lemma fit_pos {r : ℝ} (hr : 0 < r) (S : Finset (LV n)) (u : LV n) : 0 < fitness r S u := by
  unfold fitness; split_ifs <;> linarith

lemma sumP (r : ℝ) (S : Finset (LV n)) (x : Finset (LV n) → ℝ) :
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

lemma sum_one (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (S : Finset (LV n)) :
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

lemma gen_eq (r : ℝ) (S : Finset (LV n)) (x : Finset (LV n) → ℝ) :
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

theorem fix_iff (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (x : Finset (LV n) → ℝ) :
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
