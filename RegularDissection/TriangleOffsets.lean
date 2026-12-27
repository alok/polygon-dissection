import RegularDissection.BarycentricGrid

/-! The two independent translations are parallel to the triangle sides.
The three directed steps are rotations of one oriented side. -/
noncomputable section
open Set Pentagon Filter
open OddFour (vertex)
namespace RegularDissection.Tri

def edge (N : ℕ) := (N:ℝ)⁻¹ • (vertex 3 1 - vertex 3 2)

def offset (N : ℕ) (q : Point) : Plane := (N:ℝ)⁻¹ •
  ((q.1:ℝ) • (vertex 3 0 - vertex 3 2) + (q.2:ℝ) • (vertex 3 1 - vertex 3 2))

theorem edge_flip (N : ℕ) : reflectLinear (edge N) = -edge N := by
  rw [edge,map_smul,map_sub,vertex_reflect,vertex_reflect,
    show -(1:Fin 3) = 2 by decide,show -(2:Fin 3) = 1 by decide]
  module

theorem offset_step (N : ℕ) (q d : Point) (j : ℕ) :
    offset N (step q d j) = offset N q + (j+1:ℝ) • offset N d := by
  simp only [offset,step]
  push_cast
  module

def cells (N : ℕ) (w : Weight) (q : Point) := shift (offset N q) w

theorem along_offset {w : Weight} {d : Point} {N : ℕ} (i : Fin 3)
    (h : offset N d = spin i (edge N)) :
    Along 3 (edge N) true (cells N w) d := by
  refine ⟨i,?_⟩
  intro x j
  funext z
  simp only [cells,shift,offset_step,h,side,ite_true]
  congr 1
  abel

theorem grid (N : ℕ) {w : Weight} (hw : HasRule w) :
    Grid 3 (edge N) true (cells N w) := by
  refine ⟨fun x => hw.shift _,along_offset 0 ?_,along_offset 1 ?_,along_offset 2 ?_⟩
  · simp [edge,offset]
  · simp only [edge,offset,map_smul,map_sub,vertex_spin,
      show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide]
    push_cast
    module
  simp only [edge,offset,map_smul,map_sub,vertex_spin,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide]
  push_cast
  module

theorem affine_offset (N : ℕ) (q : Point) (i : Fin 3) (x : Plane) :
    basis.coord i (x - offset N q) =
      basis.coord i x - (N:ℝ)⁻¹ *
      ((q.1:ℝ) * (basis.coord i (vertex 3 0) - basis.coord i (vertex 3 2)) +
       (q.2:ℝ) * (basis.coord i (vertex 3 1) - basis.coord i (vertex 3 2))) := by
  let f := basis.coord i
  have hl (a b : Plane) : f.linear (a-b) = f a-f b := f.linear_apply_vsub _ _
  have he : f (x-offset N q) = -f.linear (offset N q)+f x := by
    simpa [sub_eq_neg_add] using f.map_vadd x (-offset N q)
  rw [he]
  simp only [offset,map_smul,map_add,hl,smul_eq_mul,f]
  ring

theorem bary_offset {N : ℕ} (hN : 0 < N) (q : Point) (x : Plane) :
    bary N 0 (x-offset N q) = bary N 0 x-q.1 ∧
    bary N 1 (x-offset N q) = bary N 1 x-q.2 ∧
    bary N 2 (x-offset N q) = bary N 2 x+q.1+q.2 := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  norm_num [bary,affine_offset,coord_vertex]
  refine ⟨?_,?_,?_⟩
  all_goals field_simp
  ring

end RegularDissection.Tri
