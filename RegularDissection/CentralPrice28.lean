import RegularDissection.CentralKernel28

open MeasureTheory
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central.Kernel
open Direct

variable {G : Diagram} {m n : ℕ} {W : Set ℂ}

/-- A bound at the actual edge (a,b), simultaneously in all references.
    The areas of the cells are used only once. -/
theorem price (K : Kernel G n W)
    {f : Fin m → ℂ → ℝ} (support : ∀ j, available G W j.val (f j))
    {M : ℝ} (nn : 0 ≤ M) (bound : ∀ j x, |f j x| ≤ M) (a : ℤ) (b : ℂ) :
    ∑ w ∈ K.paths, K.μ w * ∑' t : Fin m × ℂ,
        |send (jump G t.1.val) (body G) (K.rowScale t.1.val (f t.1)) w t.2 *
          G.flux (hit m a b) w.1 t.1.val t.2| ≤
      volume.real W / volume.real (body G) * (4*(2:ℝ)^n*((10000/9801)*M)) := by
  rw [← K.parts.all_mass]
  refine G.table_price K.actual (fun w _ => K.positive w)
    (f := fun w t => send (jump G t.1.val) (body G)
      (K.rowScale t.1.val (f t.1)) w t.2) (by positivity) ?_ a b
  intro w _ t
  unfold send
  split
  · exact (tighter (K.capacity (support t.1) t.2)).trans
      (mul_le_mul_of_nonneg_left (bound _ _) (by norm_num))
  · rw [abs_zero]; positivity

theorem repeat_price (K : Kernel G n ((2:ℝ) • body G))
    {f : Fin m → ℂ → ℝ} (support : ∀ j x, f j x ≠ 0 → x ∈ body G)
    {M : ℝ} (nn : 0 ≤ M) (bound : ∀ j x, |f j x| ≤ M) (a : ℤ) (b : ℂ) :
    ∑ w ∈ K.paths, K.μ w * ∑' t : Fin m × ℂ,
        |send (jump G t.1.val) (body G) (K.rowScale t.1.val (f t.1)) w t.2 *
          G.flux (hit m a b) w.1 t.1.val t.2| ≤
      (160000/9801)*(2:ℝ)^n*M := by
  refine (K.price (fun j x hx => second G (body_convex G) (body_symmetric G)
    (body_rot G) (support j x hx) j.val) nn bound a b).trans ?_
  rw [dilated,mul_div_cancel_right₀ _ (body_area G).ne']
  exact le_of_eq (by ring)

end RegularDissection.Frame.Central.Kernel
