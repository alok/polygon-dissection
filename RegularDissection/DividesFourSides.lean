import RegularDissection.PhasePicks
import RegularDissection.Remaining

/-! The first sufficient condition on the original polygon and isometries. -/
namespace RegularDissection

theorem four_blocks {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (ho : Odd b) :
    CanDissect (a*b) (4*a) := by
  let _ : NeZero a := ⟨by omega⟩
  let _ : NeZero b := ⟨by omega⟩
  obtain ⟨p⟩ := Blocks.Phase.exists_phase ha hb ho
  obtain ⟨q⟩ := p.directions
  exact q.dissection (by show 0 < a; omega) p.period

theorem divides_four_sides : DividesFourSides :=
  divides_four_remaining.mpr fun _ _ ha hb ho => four_blocks ha hb ho

end RegularDissection
