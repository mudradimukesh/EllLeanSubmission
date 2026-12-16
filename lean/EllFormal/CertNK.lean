import EllFormal.ResPoly
import EllFormal.CertK
import EllFormal.CertN

/-!
# Per-`n` certificates checked with the Kronecker engine

Piece variable `v = x₀` (`v = r`, or `v = s = 1/r` on the tail piece).  `P_{ijab}(v) = tab[i][j][2a+b](v) / L`.
-/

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
variable (pc : PieceK)

def raw (i j a b : ℕ) : List ℤ := ((pc.tab.getD i []).getD j []).getD (2 * a + b) []
def Pf (n : ℕ) (i j a b : ℕ) : Ex :=
  if i ≤ n ∧ j ≤ n ∧ a ≤ 1 ∧ b ≤ 1 then ex1 0 (pc.raw i j a b) else .c 0
def rN : Ex := if pc.inf then .c 1 else .v 0
def rD : Ex := if pc.inf then .v 0 else .c 1
def bnd (n : ℕ) : Ex :=
  .add (.add (.mul (.c n) (.add (pc.Pf n 1 0 0 0) (pc.Pf n 0 1 0 0))) (pc.Pf n 0 0 1 0)) (pc.Pf n 0 0 0 1)
def bz (n : ℕ) : Ex := .add (pc.bnd n) (.mul (rpow (.add (.c (-pc.bc)) (.v 0)) pc.bk) (ex1 0 pc.bQ))

def chk (n : ℕ) : Bool :=
  decide (0 < pc.L) && decide (0 < pc.dQ) &&
  (pc.raw 0 0 0 0).all (fun c => decide (c = 0)) &&
  kcheck [pc.bx] (pc.Pf n n n 1 1) &&
  decide (pc.bk = 0 ∨ (if pc.inf then pc.bc ≤ 0 else pc.bc ≤ 1)) &&
  kcheck [pc.bx] (pc.bz n) && kcheck [pc.bx] (.neg (pc.bz n)) &&
  kcheck [pc.bx] (exs (.mul (.c pc.dQ) (ex1 0 pc.bQ)) (.c 1)) &&
  (transient n).all fun s =>
    kcheck [pc.bx] (resGH n s.1 s.2.1 s.2.2.1 s.2.2.2 pc.rN pc.rD (.c pc.L) (pc.Pf n))

end PieceK

def chkCoverK : List PieceK → ℤ → ℤ → Bool
  | [], _, _ => false
  | pc :: ps, num, den =>
    decide (0 < pc.bx.q) &&
    if pc.inf then ps.isEmpty && decide (pc.bx.a = 0) && decide (pc.bx.q * den ≤ pc.bx.b * num) && decide (0 < num)
    else decide (pc.bx.a * den ≤ num * pc.bx.q) && chkCoverK ps pc.bx.b pc.bx.q

def chkNK (n : ℕ) (ps : List PieceK) : Bool :=
  decide (2 ≤ n) && chkCoverK ps 1 1 && ps.all (fun pc => pc.chk n)

end PC
end
