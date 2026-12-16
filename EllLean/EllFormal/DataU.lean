import EllFormal.CertU
import EllFormal.DataN

/-! Untrusted reader for uniform family certificates. -/

namespace PC

def nextR2 : M R2 := do
  let k ← nextN
  (List.range k).mapM fun _ => nextPoly

def nextBx : M Bx := do
  let a ← nextI
  let b ← nextI
  let q ← nextI
  pure ⟨a, b, q, 0⟩

def parseU (s : String) : FamU :=
  let go : M FamU := do
    let kind ← nextN
    let ra ← nextQ
    let B1 ← nextBx
    let B2 ← nextBx
    let n0 ← nextN
    let mode ← nextN
    let N ← (List.range 13).mapM fun _ => nextR2
    let Dn ← nextR2
    let k1 ← nextN
    let k2 ← nextN
    let Q ← nextR2
    pure { kind := kind, ra := ra, B1 := B1, B2 := B2, n0 := n0, mode := mode, N := N.toArray, Dn := Dn,
           k1 := k1, k2 := k2, Q := Q }
  (go.run ⟨toks s, 0⟩).1

end PC
