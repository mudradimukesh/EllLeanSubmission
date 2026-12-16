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
