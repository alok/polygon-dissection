import RegularDissection.RayLayout
import RegularDissection.AffineTests
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination

/-! Barycentric coordinates of the original triangle. Full affine span
follows from the nonempty interior already used for dissection. -/
noncomputable section
open Set Pentagon Filter
open OddFour (vertex polygon_interior_nonempty vertex_root reflect_complex)
open scoped ComplexConjugate
namespace RegularDissection.Tri

theorem vertices_span : affineSpan ℝ (range (vertex 3)) = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior (polygon_interior_nonempty (by decide : 3 ≤ 3))

def basis : AffineBasis (Fin 3) ℝ Plane where
  toFun := vertex 3
  tot' := vertices_span
  ind' := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq _ _ (n := 2) (by simp),
      ← direction_affineSpan, vertices_span, AffineSubspace.direction_top,finrank_top]
    exact finrank_euclideanSpace_fin

theorem coord_vertex (i j : Fin 3) :
    basis.coord i (vertex 3 j) = if i = j then 1 else 0 := basis.coord_apply i j

theorem vertex_spin (i j : Fin 3) : spin i (vertex 3 j) = vertex 3 (i+j) := by
  have h (k : Fin 3) : vertex 3 k = spin k (complexToPlane 1) := by
    rw [vertex_root,spin_complex,mul_one]
  rw [h,h,spin_add]

theorem vertex_reflect (j : Fin 3) : reflectLinear (vertex 3 j) = vertex 3 (-j) := by
  have h (k : Fin 3) : vertex 3 k = spin k (complexToPlane 1) := by
    rw [vertex_root,spin_complex,mul_one]
  rw [h,h]
  change reflectIsometry _ = _
  rw [reflect_spin,reflect_complex,map_one]

theorem coord_move (i j : Fin 3) (T : Plane →ₗ[ℝ] Plane) (p : Fin 3 → Fin 3)
    (h : ∀ k, T (vertex 3 k) = vertex 3 (p k)) (e : ∀ k, i = p k ↔ j = k)
    (x : Plane) : basis.coord i (T x) = basis.coord j x := by
  have he : (basis.coord i).comp T.toAffineMap = basis.coord j := by
    apply AffineMap.ext_on vertices_span
    rintro _ ⟨k,rfl⟩
    change basis.coord i (T (vertex 3 k)) = _
    simp only [h,coord_vertex,e]
  exact DFunLike.congr_fun he x

theorem coord_spin (i j : Fin 3) (x : Plane) :
    basis.coord i (spin j x) = basis.coord (i-j) x :=
  coord_move i (i-j) (spin j).toLinearEquiv.toLinearMap (j+·) (vertex_spin j)
    (fun k => by rw [sub_eq_iff_eq_add,add_comm]) x

theorem coord_reflect (i : Fin 3) (x : Plane) :
    basis.coord i (reflectLinear x) = basis.coord (-i) x :=
  coord_move i (-i) reflectLinear.toLinearEquiv.toLinearMap Neg.neg vertex_reflect
    (fun k => by rw [neg_eq_iff_eq_neg]) x

theorem affine_coordinate (f : Plane →ᵃ[ℝ] ℝ) : Coordinate f := by
  refine ⟨f.linear (complexToPlane 1), f.linear (complexToPlane Complex.I), f 0, ?_⟩
  intro z
  have he : complexToPlane z = z.re • complexToPlane 1 + z.im • complexToPlane Complex.I := by
    rw [← map_smul,← map_smul,← map_add]
    simp [Complex.real_smul]
  have hf (u : Plane) : f u = f.linear u + f 0 := by
    simpa using f.map_vadd (0 : Plane) u
  dsimp only
  rw [he,hf,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end RegularDissection.Tri
