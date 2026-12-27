import RegularDissection.WideSector
import RegularDissection.TriangleMultiple

/-! The second sufficient condition. The same construction covers all
multipliers at least two for each odd n at least five. -/
namespace RegularDissection

theorem sides_divide_twice : SidesDivideTwice := by
  apply odd_multiples_remaining.mpr
  intro n m hn ho hm
  by_cases h : 5 ≤ n
  · obtain ⟨s,rfl⟩ : ∃ s, m = s+2 := ⟨m-2,by omega⟩
    exact odd_wide h ho s
  obtain ⟨a,ha⟩ := ho
  have : n = 3 := by omega
  rw [this]
  exact triangle_multiple m (by omega)

end RegularDissection
