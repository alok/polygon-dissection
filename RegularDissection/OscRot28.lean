import RegularDissection.OscBall28
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Metric
noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable (G : Diagram)

def backwards (j : ℤ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun x := -G.rot j x
  invFun y := G.rot (-j) (-y)
  map_add' x y := by rw [G.rot_add,neg_add]
  map_smul' t x := by
    change -(G.rot j (t • x)) = t • (-G.rot j x)
    unfold Diagram.rot
    rw [mul_smul_comm,smul_neg]
  left_inv x := by
    change G.rot (-j) (- - G.rot j x) = x
    rw [neg_neg,← G.rot_shift,neg_add_cancel]
    simp [Diagram.rot,dir,turn]
  right_inv y := by
    change -G.rot j (G.rot (-j) (-y)) = y
    rw [revisit,neg_neg]
  norm_map' x := by
    change ‖-G.rot j x‖ = ‖x‖
    rw [norm_neg,G.rot_norm]

theorem turn_integral (j : ℤ) (y : ℂ) (f : ℂ → ℝ) :
    (∫ u, f (y-G.rot j u)) = ∫ x, f x := by
  let L := backwards G j
  exact (L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun z => f (y+z))).trans (integral_add_left_eq_self f y)

theorem turn_integrable (j : ℤ) (y : ℂ) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun u => f (y-G.rot j u)) := by
  have h : Integrable (fun z => f (y+z)) :=
    (measurePreserving_add_left volume y).integrable_comp_of_integrable hf
  have he : (fun u => f (y-G.rot j u)) = (fun z => f (y+z)) ∘ (backwards G j) := by
    funext u
    change f (y-G.rot j u) = f (y + -G.rot j u)
    rw [sub_eq_add_neg]
  rw [he]
  exact (backwards G j).measurePreserving.integrable_comp_of_integrable h

end RegularDissection.Frame.Central
