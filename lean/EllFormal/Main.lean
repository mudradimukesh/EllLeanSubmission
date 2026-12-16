import EllFormal.UData
import EllFormal.N2
import EllFormal.N3
import EllFormal.N4
import EllFormal.N5
import EllFormal.N6
import EllFormal.N7
import EllFormal.N8
import EllFormal.N9
import EllFormal.N10
import EllFormal.N11
import EllFormal.N12
import EllFormal.N13
import EllFormal.N14
import EllFormal.N15
import EllFormal.N16
import EllFormal.N17
import EllFormal.N18
import EllFormal.N19
import EllFormal.N20
import EllFormal.N21
import EllFormal.N22
import EllFormal.N23
import EllFormal.N24
import EllFormal.N25
import EllFormal.N26
import EllFormal.N27
import EllFormal.N28
import EllFormal.N29
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Main theorem: every ℓ-graph is a suppressor of selection for the Birth–death Moran process

`ℓ_{2n+2}` (`EllGraph.G n`, `n ≥ 2`): the clique `K_{2n}` split into halves `A`, `B` of size `n`, a hub `a`
joined to all of `A`, a hub `b` joined to all of `B`, and the edge `ab`.

For every `r > 1`, the fixation probability of a single mutant placed uniformly at random,
`(1/N) Σ_v x({v})` with `x` the (unique) fixation-probability function of the Birth–death process,
is strictly smaller than the fixation probability `phi0 r N = (1 - r⁻¹)/(1 - r⁻ᴺ)` of the complete graph
(equivalently, of any well-mixed population) of the same size `N = 2n+2`.
-/

open Finset BdMoran EllGraph

namespace PC

theorem suppress_of_certAt {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 1 < r) (hc : CertAt n r)
    {x : Finset (LV n) → ℝ} (hx : (G n).IsFixation r x) :
    (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  obtain ⟨Pc, h0, h1, hres, hneg⟩ := hc
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                                         linarith
  apply suppression_of_lumped_cert hn hr hx (fun a b c d => ((n : ℝ) - 1) * Pc a b c d)
  · simp only [h0, mul_zero]
  · exact mul_nonneg hn1.le h1
  · intro cA cB hA hB hcA hcB hhA hhB h0' h1'
    exact lumped_of_resChain hn (by linarith) Pc cA cB hA hB hcA hcB hhA hhB (hres cA cB hA hB hcA hcB hhA hhB h0' h1')
  · have := mul_neg_of_pos_of_neg hn1 hneg
    linarith

end PC

set_option maxRecDepth 100000 in
/-- **Every ℓ-graph suppresses selection under Birth–death updating** (uniform initialisation). -/
theorem ell_graph_suppressor (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 1 < r)
    (x : Finset (LV n) → ℝ) (hx : (G n).IsFixation r x) :
    (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  by_cases hsmall : n ≤ 29
  · interval_cases n
    · exact PC.N2.suppresses r hr hx
    · exact PC.N3.suppresses r hr hx
    · exact PC.N4.suppresses r hr hx
    · exact PC.N5.suppresses r hr hx
    · exact PC.N6.suppresses r hr hx
    · exact PC.N7.suppresses r hr hx
    · exact PC.N8.suppresses r hr hx
    · exact PC.N9.suppresses r hr hx
    · exact PC.N10.suppresses r hr hx
    · exact PC.N11.suppresses r hr hx
    · exact PC.N12.suppresses r hr hx
    · exact PC.N13.suppresses r hr hx
    · exact PC.N14.suppresses r hr hx
    · exact PC.N15.suppresses r hr hx
    · exact PC.N16.suppresses r hr hx
    · exact PC.N17.suppresses r hr hx
    · exact PC.N18.suppresses r hr hx
    · exact PC.N19.suppresses r hr hx
    · exact PC.N20.suppresses r hr hx
    · exact PC.N21.suppresses r hr hx
    · exact PC.N22.suppresses r hr hx
    · exact PC.N23.suppresses r hr hx
    · exact PC.N24.suppresses r hr hx
    · exact PC.N25.suppresses r hr hx
    · exact PC.N26.suppresses r hr hx
    · exact PC.N27.suppresses r hr hx
    · exact PC.N28.suppresses r hr hx
    · exact PC.N29.suppresses r hr hx
  · push_neg at hsmall
    exact PC.suppress_of_certAt hn hr (PC.unif_sound _ _ _ _ PC.UData.chk n hsmall r hr) hx

#print axioms ell_graph_suppressor

/-! ## Existence and uniqueness of the fixation probability, and the unconditional statement -/

namespace EllGraph

lemma gen_add (n : ℕ) (r : ℝ) (f g : Finset (LV n) → ℝ) (S : Finset (LV n)) :
    (G n).gen r (f + g) S = (G n).gen r f S + (G n).gen r g S := by
  simp only [FGraph.gen, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _; ring

lemma gen_smul (n : ℕ) (r c : ℝ) (f : Finset (LV n) → ℝ) (S : Finset (LV n)) :
    (G n).gen r (c • f) S = c * (G n).gen r f S := by
  simp only [FGraph.gen, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _; ring

/-- the boundary-value operator whose inverse image of `1_{univ}` is the fixation probability -/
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

end EllGraph

/-- **Main theorem (unconditional form).** For every `n ≥ 2` and every `r > 1`, the Birth–death process on
`ℓ_{2n+2}` has a unique fixation-probability function `x`, and the fixation probability under uniform
initialisation is strictly smaller than that of the complete graph `K_{2n+2}`: `ℓ_{2n+2}` is a suppressor. -/
theorem ell_graphs_are_suppressors (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 1 < r) :
    ∃! x : Finset (LV n) → ℝ, (G n).IsFixation r x ∧
      (∑ v, x {v}) / ((2 * n + 2 : ℕ) : ℝ) < FGraph.phi0 r (2 * n + 2) := by
  obtain ⟨x, hx, huniq⟩ := EllGraph.fixation_exists_unique n hn r (by linarith)
  exact ⟨x, ⟨hx, ell_graph_suppressor n hn r hr x hx⟩, fun y hy => huniq y hy.1⟩

#print axioms ell_graphs_are_suppressors
