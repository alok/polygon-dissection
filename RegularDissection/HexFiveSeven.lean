import RegularDissection.HexTable

/-! Read the stored coordinates in h5.6 and ctrl7 in the basis at
60 degrees. The original entries are three times the centroid. -/
namespace RegularDissection.Hex
open Move

def repeatTurn : ℕ → Move
  | 0 => T 0 0
  | i+1 => seq (repeatTurn i) R

def moved (j : ℕ) := seq (T (-1) 1) (repeatTurn j)

def five : List Move := [T 0 0,S,moved 1,moved 3,moved 5]
def seven : List Move :=
  [T 0 0,repeatTurn 3,S,seq S (repeatTurn 3),moved 0,moved 2,moved 4]

def fiveCells : List Code := [
  (-4,3,-1),(-4,3,0),(-1,3,-3),(-4,0,2),(-2,-1,1),
  (3,-3,-1),(1,-2,-1),(3,0,-4),(3,1,-5),(-2,-4,4),
  (-2,2,-2),(1,-5,3),(-2,-2,2),(0,-5,3),(-1,-4,4),
  (1,-2,0),(1,1,-3),(3,0,-5),(-4,-2,4),(3,-5,1),
  (-4,-1,4),(3,-5,0),(-2,1,-1),(4,-4,-2),(-2,1,0),
  (2,-2,-1),(-3,0,1),(-1,2,-2),(4,-4,-1),(1,-1,-2)]

set_option maxRecDepth 8192 in
theorem five_checked : check five fiveCells 5 = true := by decide +kernel

def sevenCells : List Code := [
  (1,-2,-1),(-3,-5,6),(-6,2,3),(2,-7,4),(6,-3,-5),
  (5,-4,-3),(5,-7,1),(-6,-2,6),(-6,5,0),(-6,5,-1),
  (1,5,-7),(-1,4,-5),(-5,-2,6),(-6,4,0),(-6,-1,5),
  (-5,5,-1),(4,0,-6),(6,-3,-4),(6,-4,-3),(6,-5,-2),
  (4,-7,1),(3,-7,2),(4,0,-5),(-4,0,3),(-1,-5,4),
  (-1,3,-4),(3,-6,2),(1,2,-5),(-4,2,0),(-3,-2,4),
  (-3,3,-1),(2,-5,1),(3,-1,-3),(3,-2,-3),(3,-3,-2),
  (3,-4,-1),(-2,-1,2),(2,-2,-1),(2,-4,1),(-1,2,-2),
  (1,-1,-2),(1,-2,0)]

set_option maxRecDepth 8192 in
theorem seven_checked : check seven sevenCells 7 = true := by decide +kernel

end RegularDissection.Hex

namespace RegularDissection
open Hex

theorem hex_five : CanDissect 6 5 := Hex.realize (by decide : 0 < 5) five_checked
theorem hex_seven : CanDissect 6 7 := Hex.realize (by decide : 0 < 7) seven_checked

end RegularDissection
