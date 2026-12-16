import EllFormal.CertN

/-! Reading per-`n` certificate data from a whitespace-separated token string.
The parser is untrusted: soundness of `suppress_of_chkN` holds for *any* list of pieces. -/

namespace PC

def parseQ (t : String) : ℚ :=
  match t.splitOn "/" with
  | [a] => ((a.toInt?).getD 0 : ℚ)
  | [a, b] => ((a.toInt?).getD 0 : ℚ) / (((b.toNat?).getD 1 : ℕ) : ℚ)
  | _ => 0

def toks (s : String) : Array String :=
  (((s.replace "\n" " ").splitOn " ").filter (fun t => t ≠ "")).toArray

structure St where
  t : Array String
  i : ℕ

abbrev M := StateM St

def nextQ : M ℚ := modifyGet fun st => (parseQ (st.t.getD st.i "0"), { st with i := st.i + 1 })
def nextI : M ℤ := do let q ← nextQ; pure q.num
def nextN : M ℕ := do let q ← nextQ; pure q.num.toNat
def nextPoly : M (List ℚ) := do
  let k ← nextN
  (List.range k).mapM fun _ => nextQ

def tabOfTheta (n : ℕ) (θ : ℕ → List ℚ) : Array (List ℚ) :=
  ((List.range (n + 1)).flatMap fun i => (List.range (n + 1)).flatMap fun j =>
    [(0, 0), (0, 1), (1, 0), (1, 1)].map fun (ab : ℕ × ℕ) =>
      quadPH θ (Coef.ofInt (i : ℤ)) (Coef.ofInt (j : ℤ)) (Coef.ofInt (n : ℤ)) ab.1 ab.2).toArray

def nextPiece (n : ℕ) : M PieceN := do
  let inf ← nextN
  let a ← nextI
  let b ← nextI
  let q ← nextI
  let d ← nextN
  let L ← nextI
  let bc ← nextI
  let bk ← nextN
  let bQ ← nextPoly
  let mode ← nextN
  let tab ← if mode = 1 then do
      let th ← (List.range 13).mapM fun _ => nextPoly
      pure (tabOfTheta n (fun k => th.getD k []))
    else do
      let l ← (List.range ((n + 1) * (n + 1) * 4)).mapM fun _ => nextPoly
      pure l.toArray
  pure { inf := inf = 1, bx := ⟨a, b, q, d⟩, L := L, tab := tab, bc := bc, bk := bk, bQ := bQ }

def parseN (s : String) : ℕ × List PieceN :=
  let go : M (ℕ × List PieceN) := do
    let n ← nextN
    let k ← nextN
    let ps ← (List.range k).mapM fun _ => nextPiece n
    pure (n, ps)
  (go.run ⟨toks s, 0⟩).1

end PC
