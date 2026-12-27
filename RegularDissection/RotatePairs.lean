import RegularDissection.PairSums

/-! Rotation of the whole list of pairs and the decomposition into blocks. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Blocks.Steps
variable {n N L k : ℕ} [NeZero n] {s : ℝ} {u : Signal}

theorem rotate_jump (i : Fin n) (j l : Option (Fin n)) (x : Plane) :
    spin i (jump N L k j l x) = jump N L k (j.map (i+·)) (l.map (i+·)) (spin i x) := by
  simp only [jump,move_apply,map_add,map_nsmul,map_sub,offset_spin]

theorem Paired.rotate (h : Paired n N L k (enlarged n s) u) (i : Fin n) :
    Paired n N L k (enlarged n s) (push (spin i).toIsometryEquiv u) := by
  let g := (spin i).toIsometryEquiv
  induction h with
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he ih => exact ih.congr (push_congr g he)
  | step j l E hr he hk =>
    change Paired _ _ _ _ _ (push g (ink E) + push g (ink (jump N L k j l '' E)))
    let f := jump N L k (j.map (i+·)) (l.map (i+·))
    have eq (x : Plane) : g (jump N L k j l x) = f (g x) := rotate_jump _ _ _ _
    have hf : g '' (jump N L k j l '' E) = f '' (g '' E) := by
      rw [image_image,image_image]
      exact congrArg (fun u => u '' E) (funext eq)
    rw [push_ink,push_ink,hf]
    refine .step _ _ _ (rule_image hr g) ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩; exact spin_enlarged i (he hx)
    rintro _ ⟨x,hx,rfl⟩
    change f (g x) ∈ enlarged n s
    rw [← eq]
    exact spin_enlarged i (hk hx)

end RegularDissection.Blocks.Steps
