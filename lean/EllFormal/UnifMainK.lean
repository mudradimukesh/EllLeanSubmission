import EllFormal.CertK

/-!
# Assembling the uniform families: every `ℓ_{2n+2}` with `n ≥ 30` suppresses selection

`chkAllU W M Bs I` checks the window family `W`, the middle family `M`, a chain `Bs` of bulk families and
the tail family `I`, together with the inequalities between their boxes that make them cover all `r > 1`.
-/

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

/-- what a certificate at `(n, r)` provides -/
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

/-- `1/n ≤ b/q` for `n ≥ n0` when `q ≤ n0 b`, `q > 0` -/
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
