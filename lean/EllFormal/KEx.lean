import EllFormal.CertU

namespace PC

inductive Ex where
  | c : ℤ → Ex
  | v : ℕ → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | neg : Ex → Ex

namespace Ex
noncomputable def eval (xs : List ℝ) : Ex → ℝ
  | c z => z
  | v i => xs.getD i 0
  | add a b => eval xs a + eval xs b
  | mul a b => eval xs a * eval xs b
  | neg a => - eval xs a
end Ex

noncomputable instance : Coef Ex where
  zero := .c 0
  add := .add
  mul := .mul
  neg := .neg
  ofInt := .c
  isZ _ := false
  boxnn _ _ := false
  boxpos _ _ := false
  degs _ := []
  ev := Ex.eval
  ev_zero _ := by simp [Ex.eval]
  ev_add _ _ _ := rfl
  ev_mul _ _ _ := rfl
  ev_neg _ _ := rfl
  ev_ofInt _ _ := rfl
  isZ_ev _ _ h := by simp at h
  boxnn_ev _ _ _ h _ := by simp at h
  boxpos_ev _ _ _ h _ := by simp at h

/-- per-variable data for homogeneous Kronecker evaluation -/
def padd' : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => (a + b) :: padd' l m
def pmax : List ℕ → List ℕ → List ℕ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => max a b :: pmax l m

/-- `Π Z_i^(D_i - d_i)` -/
def zpad (Z : List ℤ) : List ℕ → List ℕ → ℤ
  | D :: Ds, d :: ds => (Z.headD 1) ^ (D - d) * zpad Z.tail Ds ds
  | D :: Ds, [] => (Z.headD 1) ^ D * zpad Z.tail Ds []
  | [], _ => 1

/-- pass 1: degrees and majorant (at Y = 1) -/
def degMaj (U Z : List ℕ) : Ex → List ℕ × ℕ
  | .c z => ([], z.natAbs)
  | .v i => (List.replicate i 0 ++ [1], U.getD i 0)
  | .add a b =>
    let (da, ma) := degMaj U Z a
    let (db, mb) := degMaj U Z b
    let D := pmax da db
    (D, ma * (zpad (Z.map Int.ofNat) D da).toNat + mb * (zpad (Z.map Int.ofNat) D db).toNat)
  | .mul a b =>
    let (da, ma) := degMaj U Z a
    let (db, mb) := degMaj U Z b
    (padd' da db, ma * mb)
  | .neg a => degMaj U Z a

/-- pass 2: homogeneous value at the Kronecker point -/
def homVal (U Z : List ℤ) : Ex → List ℕ × ℤ
  | .c z => ([], z)
  | .v i => (List.replicate i 0 ++ [1], U.getD i 0)
  | .add a b =>
    let (da, va) := homVal U Z a
    let (db, vb) := homVal U Z b
    let D := pmax da db
    (D, va * zpad Z D da + vb * zpad Z D db)
  | .mul a b =>
    let (da, va) := homVal U Z a
    let (db, vb) := homVal U Z b
    (padd' da db, va * vb)
  | .neg a => let (d, v) := homVal U Z a; (d, -v)

/-- all base-`2^w` digits of `K` (with `L` digits) are `< 2^(w-1)`, and `K < 2^(wL)` -/
def smallDigits (w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, K, L => decide (L = 1) && decide (K < 2 ^ (w - 1))
  | f + 1, K, L =>
    if L ≤ 1 then decide (L = 1) && decide (K < 2 ^ (w - 1))
    else
      let h := L / 2
      smallDigits w f (K % 2 ^ (w * h)) h && smallDigits w f (K / 2 ^ (w * h)) (L - h)

/-- Kronecker box check. `bx` gives `x_i ∈ [a_i/q_i, b_i/q_i]` (variable `i`). -/
def kcheck (bx : List Bx) (e : Ex) : Bool :=
  let Um := bx.map fun B => B.a.natAbs + B.b.natAbs
  let Zm := bx.map fun B => 2 * B.q.natAbs
  let (D, M) := degMaj Um Zm e
  let w := Nat.log2 M + 3
  let B : ℕ := 2 ^ w
  -- strides
  let strides := (D.foldl (fun (acc : List ℕ × ℕ) d => (acc.1 ++ [acc.2], acc.2 * (d + 1))) ([], 1))
  let L := strides.2
  let Ys := strides.1.map fun s => (B : ℤ) ^ s
  let U := (bx.zip Ys).map fun (Bx', Y) => Bx'.a + Bx'.b * Y
  let Z := (bx.zip Ys).map fun (Bx', Y) => Bx'.q * (1 + Y)
  let (_, K) := homVal U Z e
  decide (0 ≤ K) && smallDigits w (Nat.log2 L + 2) K.toNat L

end PC
