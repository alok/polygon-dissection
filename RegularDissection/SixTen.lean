import RegularDissection.RadialFold
import RegularDissection.RadialTables

/-! The first family beyond the two divisibility criteria. -/
namespace RegularDissection

theorem six_ten (t : ℕ) (ht : 0 < t) : CanDissect (6*t) (10*t) := by
  let _ : NeZero (2*t) := ⟨by omega⟩
  obtain ⟨_,h⟩ := Radial.tables (a := 2*t) (⟨t,by omega⟩) (by omega)
    Radial.small_checked Radial.large_checked
  exact Residues.ten ht h

end RegularDissection
