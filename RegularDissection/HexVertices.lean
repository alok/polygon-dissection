import RegularDissection.HexSet
import RegularDissection.Rotation

noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.MirrorRows
open OddFour (polygon vertex)
def east : Plane := !₂[(1:ℝ)/2,-Real.sqrt 3/2]
def north : Plane := !₂[(1:ℝ)/2,Real.sqrt 3/2]

theorem hex_vertices :
    vertex 6 0 = east+north ∧ vertex 6 1 = north ∧ vertex 6 2 = -east ∧
    vertex 6 3 = -(east+north) ∧ vertex 6 4 = -north ∧ vertex 6 5 = east := by
  have h (i : Fin 6) (θ : ℝ) (he : 2*Real.pi*(i.val:ℝ)/(6:ℕ) = θ) :
      vertex 6 i = !₂[Real.cos θ,Real.sin θ] := by rw [vertex,he]
  rw [h 0 0 (by simp),h 1 (Real.pi/3) (by norm_num; ring),
    h 2 (Real.pi-Real.pi/3) (by norm_num; ring),h 3 Real.pi (by norm_num; ring),
    h 4 (Real.pi+Real.pi/3) (by norm_num; ring),h 5 (2*Real.pi-Real.pi/3) (by norm_num; ring)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Plane.ext <;>
    norm_num [east,north,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub,
      Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring

theorem hex_set : polygon 6 = band east north := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hex_vertices
  have hp (i) : vertex 6 i ∈ polygon 6 :=
    subset_convexHull ℝ _ (mem_range_self i)
  refine Subset.antisymm (convexHull_min ?_ (band_convex ..)) ?_
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · rw [show vertex 6 ⟨0,by decide⟩ = _ from h₀]
      exact ⟨1,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · rw [show vertex 6 ⟨1,by decide⟩ = _ from h₁]
      exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · rw [show vertex 6 ⟨2,by decide⟩ = _ from h₂]
      exact ⟨-1,0,by norm_num,by norm_num,by norm_num,by simp⟩
    · rw [show vertex 6 ⟨3,by decide⟩ = _ from h₃]
      exact ⟨-1,-1,by norm_num,by norm_num,by norm_num,by module⟩
    · rw [show vertex 6 ⟨4,by decide⟩ = _ from h₄]
      exact ⟨0,-1,by norm_num,by norm_num,by norm_num,by simp⟩
    · rw [show vertex 6 ⟨5,by decide⟩ = _ from h₅]
      exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
  refine contains_band (convex_convexHull ..) (zero_mem_polygon (by decide)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact h₅ ▸ hp 5
  · exact h₁ ▸ hp 1
  · exact h₀ ▸ hp 0
  · exact h₂ ▸ hp 2
  · exact h₄ ▸ hp 4
  exact h₃ ▸ hp 3

end RegularDissection.MirrorRows
