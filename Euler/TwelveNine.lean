import Euler.TwelveArea
import Euler.TwelveData
import Euler.TwelveMoves

open OddFour (polygon)
namespace RegularDissection.Euler396.Twelve
open Seven

set_option maxRecDepth 8192 in
theorem signs : pieces.all positiveTest = true ∧ lines.all flatTest = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem cancelled : balanced (chain pieces nine 12 vertex lines) = true := by
  decide +kernel

theorem closed_cover :
    Dissects (polygon 12) (Seven.prototype r pieces 12 (by decide))
      (fun i : Fin nine.length => normalized (s := ((12:ℕ):ℝ)) (by norm_num)
        (iso r (nine.get i))) :=
  dissection (n := 12) (k := 12) (by decide) (by decide) root_eq
    (positive_of_test signs.1) (by decide) nine_valid vertex vertex_eq
    (flat_of_test signs.2) cancelled

theorem twelve_nine : CanDissect 12 9 :=
  closed_cover.canDissect (by simp [nine,row])

#print axioms RegularDissection.Euler396.Twelve.twelve_nine

end RegularDissection.Euler396.Twelve
