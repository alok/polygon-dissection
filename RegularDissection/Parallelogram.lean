import RegularDissection.Peel
import Mathlib.Tactic.Module

/-! Parallelograms in edge coordinates, including their boundaries. -/
noncomputable section
open Set Pentagon
open OddFour (Polygonal)
open OddFour.Triangle (region)

namespace RegularDissection

def parallelogram (p u v : Plane) : Set Plane :=
  {x | ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, p + a • u + b • v = x}

namespace Parallelogram

theorem convex (p u v : Plane) : Convex ℝ (parallelogram p u v) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩ r s hr hs h
  refine ⟨r*a+s*c, convex_Icc _ _ ha hc hr hs h, r*b+s*d, convex_Icc _ _ hb hd hr hs h, ?_⟩
  calc
    _ = (r+s) • p + (r*a+s*c) • u + (r*b+s*d) • v := by rw [h, one_smul]
    _ = _ := by module

theorem swap (p u v : Plane) : parallelogram p u v = parallelogram p v u := by
  apply Subset.antisymm <;> rintro _ ⟨a,ha,b,hb,rfl⟩ <;>
    exact ⟨b,hb,a,ha,by rw [add_right_comm]⟩

private theorem corner (p u v : Plane) :
    region p (p+u) (p+u+v) ⊆ parallelogram p u v := by
  refine convexHull_min ?_ (convex p u v)
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨0, by simp, 0, by simp, by simp⟩
  · exact ⟨1, by simp, 0, by simp, by simp⟩
  · exact ⟨1, by simp, 1, by simp, by simp⟩

private theorem lower (p u v : Plane) {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ 1) (h : b ≤ a) :
    p + a • u + b • v ∈ region p (p+u) (p+u+v) :=
  mem_convexHull_of_nonneg_weights3 (p₀ := p) (p₁ := p+u) (p₂ := p+u+v)
    (by simp) (by simp) (by simp) (sub_nonneg.mpr ha) (sub_nonneg.mpr h) hb
    zero_lt_one (by ring) (by module)

theorem diagonal (p u v : Plane) :
    parallelogram p u v = region p (p+u) (p+u+v) ∪ region p (p+v) (p+u+v) := by
  refine Subset.antisymm ?_ (union_subset (corner ..) ?_)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases le_total b a with h | h
    · exact .inl (lower _ _ _ hb.1 ha.2 h)
    · right
      rw [add_right_comm p u v, add_right_comm p (a • u)]
      exact lower _ _ _ ha.1 hb.2 h
  · rw [swap, add_right_comm p u v]
    exact corner ..

theorem side (p u v : Plane) : planeSide p (p+u) (p+u+v) = planeDet u v := by
  simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply]
  ring

theorem polygonal (p : Plane) {u v : Plane} (h : planeDet u v ≠ 0) :
    Polygonal (parallelogram p u v) := by
  have h₁ := triangle_polygonal (show planeSide p (p+u) (p+u+v) ≠ 0 by rwa [side])
  have h₂ := triangle_polygonal (show planeSide p (p+v) (p+u+v) ≠ 0 by
    rw [add_right_comm, side, show planeDet v u = -planeDet u v by unfold planeDet; ring]
    exact neg_ne_zero.mpr h)
  let b := fun t : Bool => if t then region p (p+u) (p+u+v) else region p (p+v) (p+u+v)
  have he : parallelogram p u v = ⋃ t, b t := by
    rw [diagonal]
    ext x
    simp [b, or_comm]
  rw [he]
  exact polygonal_union (by rintro (_|_); exact h₂; exact h₁)

theorem image (f : Plane ≃ₗᵢ[ℝ] Plane) (p u v : Plane) :
    f '' parallelogram p u v = parallelogram (f p) (f u) (f v) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a,ha,b,hb,rfl⟩, rfl⟩
    exact ⟨a,ha,b,hb, by rw [map_add, map_add, map_smul, map_smul]⟩
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨_, ⟨a,ha,b,hb,rfl⟩, by rw [map_add, map_add, map_smul, map_smul]⟩

end Parallelogram
end RegularDissection
