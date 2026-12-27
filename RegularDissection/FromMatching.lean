import RegularDissection.Polygon
import OddFour.Matching
import RegularDissection.Midpoints

/-! An application starting at the original matching, without importing
OddFour.General, OddFour.Main, or the theorem asserting existence. -/
open Set OddFour
open Pentagon (complexToPlane)
open scoped Classical

namespace RegularDissection

/-- Preserve the original scale, the motions, and the rule that selects the prototype. -/
theorem odd_four_with_motions {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    ∃ M : ℕ, 0 < M ∧ n ∣ M ∧ ∃ E : Set ℂ, Rule (· ∈ E) ∧
      RegularDissection.Dissects (polygon n) (prototype E) (motions n M) := by
  obtain ⟨M, hm, hd, E, hr, hc⟩ := matching hn ho
  obtain ⟨ι, hi, L, hL, hcount⟩ := hc
  refine ⟨M, hm, hd, E, hr, polygon_of_rule (by omega) hr (dense_generic (motionGroup n M) hL) ?_⟩
  intro x hx
  obtain ⟨z, rfl⟩ := complexToPlane.surjective x
  exact hcount z hx

theorem odd_four_from_matching {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) : CanDissect n 4 := by
  by_cases h : n = 3
  · subst n
    exact equilateral_four_pow 1
  have h5 : 5 ≤ n := by obtain ⟨a, ha⟩ := ho; omega
  obtain ⟨M, _, _, E, _, hP⟩ := odd_four_with_motions h5 ho
  exact ⟨prototype E, motions n M, hP⟩

end RegularDissection
