import RegularDissection.Refine
import OddFour.Triangle

open Set
open Pentagon (planeSide)
open OddFour (Plane polygon vertex neighbor_orientation)
open OddFour.Triangle (region half maps region_polygonal side_half)

namespace RegularDissection

/-- Repeated midpoint subdivision of any nondegenerate, positively oriented triangle. -/
theorem triangle_four_pow (r : ℕ) {a b c : Plane} (h : 0 < planeSide a b c) :
    ∃ P : Set Plane, ∃ f : Fin (4 ^ r) → (Plane ≃ᵢ Plane), Dissects (region a b c) P f := by
  induction r generalizing a b c with
  | zero =>
    rw [pow_zero]
    refine ⟨_, fun _ => IsometryEquiv.refl Plane, region_polygonal h,
      ?_, fun _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩
    change (⋃ _ : Fin 1, id '' region a b c) = region a b c
    rw [iUnion_const, image_id]
  | succ r ih =>
    have hs : 0 < planeSide (half a) (half b) (half c) := by rw [side_half]; positivity
    obtain ⟨P, f, hf⟩ := ih hs
    have d : Dissects (region a b c) (region (half a) (half b) (half c)) (maps a b c) :=
      OddFour.Triangle.dissect h
    have hc : Fintype.card (Fin 4 × Fin (4 ^ r)) = 4 ^ (r + 1) := by simp [pow_succ']
    exact ⟨P, _, (d.refine hf).reindex (Fintype.equivFinOfCardEq hc).symm⟩

/-- A triangular dissection can be refined by any power of four. -/
theorem Dissects.triangular_refinement {n t : ℕ} {a b c : Plane}
    {g : Fin t → (Plane ≃ᵢ Plane)} (d : Dissects (polygon n) (region a b c) g)
    (h : 0 < planeSide a b c) (r : ℕ) : CanDissect n (t * 4 ^ r) := by
  obtain ⟨P, f, hf⟩ := triangle_four_pow r h
  exact (d.refine hf).canDissect (by simp)

theorem equilateral_four_pow (r : ℕ) : CanDissect 3 (4 ^ r) := by
  have hr : Set.range (vertex 3) = {vertex 3 0, vertex 3 1, vertex 3 2} := by
    rw [Fin.range_fin_succ, Fin.range_fin_succ, Fin.range_fin_succ, Set.range_eq_empty,
      insert_empty_eq]
    rfl
  unfold CanDissect polygon
  rw [hr]
  exact triangle_four_pow r (neighbor_orientation (n := 3) le_rfl)

end RegularDissection
