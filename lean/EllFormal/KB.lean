import EllFormal.Poly
open PC
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def pa : List ℤ := (List.range 600).map fun k => (k : ℤ) * 12345678901234567 - 99999999999
def pb : List ℤ := (List.range 600).map fun k => (k : ℤ) * 98765432109876 + 7
theorem t : (pmul pa pb).foldl (· + ·) 0 = 39374593921246002354174985524241526700000 := by decide +kernel
