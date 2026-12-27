import RegularDissection.HexFiveSeven

/-! Finite initial cases of the 1,2 hook, from dec26/hooks.py.
The motion always acts on all six triangles at once. -/
namespace RegularDissection.Hex
open Move

def hook : List Code := [(0,0,-1),(0,1,-2),(0,-1,-1),(0,0,-2),(0,1,-3),(1,-1,-1)]

def pose (d : ℕ) (x y : ℤ) : Move :=
  seq (if d < 6 then repeatTurn d else seq S (repeatTurn (d-6))) (T x y)

def base2 : List Move := [
  pose 5 (-2) (1),pose 7 (0) (-2),pose 10 (0) (2),pose 2 (2) (-1)]

set_option maxRecDepth 8192 in
theorem base2_checked : check base2 hook 2 = true := by decide +kernel

def base7 : List Move := [
  pose 0 (-4) (2),pose 0 (3) (-6),pose 11 (-3) (4),pose 11 (2) (-3),
  pose 6 (-2) (-5),pose 6 (-1) (-5),pose 6 (0) (-5),pose 6 (1) (-5),
  pose 6 (3) (-3),pose 5 (-7) (1),pose 5 (-6) (0),pose 5 (-5) (-1),
  pose 5 (-4) (-2),pose 5 (-3) (-3),pose 1 (1) (-2),pose 1 (6) (-5),
  pose 1 (6) (-4),pose 1 (6) (-3),pose 7 (-3) (-1),pose 7 (-3) (0),
  pose 7 (1) (2),pose 7 (5) (-7),pose 7 (5) (-6),pose 4 (-1) (2),
  pose 4 (2) (2),pose 10 (-5) (2),pose 10 (-5) (3),pose 10 (-5) (4),
  pose 10 (-5) (5),pose 10 (-5) (6),pose 10 (-5) (7),pose 10 (0) (3),
  pose 3 (-3) (6),pose 3 (-2) (6),pose 3 (-1) (6),pose 8 (0) (3),
  pose 8 (3) (-3),pose 8 (4) (1),pose 8 (5) (0),pose 8 (6) (-1),
  pose 8 (7) (-2),pose 9 (1) (5),pose 9 (2) (0),pose 9 (2) (5),
  pose 9 (4) (-1),pose 2 (0) (-2),pose 2 (1) (-3),pose 2 (2) (-4),
  pose 2 (3) (3)]

set_option maxRecDepth 8192 in
theorem base7_checked : check base7 hook 7 = true := by decide +kernel

end RegularDissection.Hex
