import RegularDissection.TriangleOrder

/-! The two integer triangles use the same side length and the same
motions. This supplies all multiples of three. -/
noncomputable section
open Set Pentagon Filter
open OddFour (polygon vertex polygon_closure_interior polygon_interior_nonempty)
namespace RegularDissection

theorem triangle_multiple (m : ℕ) (hm : 1 ≤ m) : CanDissect 3 (3*m) := by
  by_cases h : m = 1
  · rw [h,Nat.mul_one]
    exact divides_sides (by decide) (dvd_refl _)
  obtain ⟨s,rfl⟩ : ∃ s : ℕ, m = s+2 := ⟨m-2,by omega⟩
  obtain ⟨N,hN,h₁,h₂⟩ := Tri.lattice_triangles (by omega : 2 ≤ s+2)
  obtain ⟨w,hw,he⟩ := Tri.selected_tile hN h₁ h₂
  have ht : IsCompact (polygon 3) := (finite_range (vertex 3)).isCompact_convexHull ℝ
  have hd := weighted_dissection ht (polygon_closure_interior (by decide))
    (polygon_interior_nonempty (by decide)) hw (he.trans (Tri.order_count hN))
  exact hd.canDissect (by simp; omega)

end RegularDissection
