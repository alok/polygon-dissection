import RegularDissection.DirectChoose28
noncomputable section
namespace RegularDissection.Frame.Direct

/-- Coordinates of the two targets and the intermediate source. -/
theorem geometry {x A V W : ℂ} {T h : ℝ} (a : ‖A‖=T) (v : ‖V‖=1) (w : ‖W‖=1)
    (anti : ‖W+V‖ ≤ h/2) :
    let y := x+A-A*V+A*V*W-A*W
    y=x+offset A V W ∧
    |‖x+A‖-T| ≤ ‖y‖+T*(h/2) ∧
    |‖x+A-A*V+A*V*W‖-T| ≤ ‖y‖ ∧
    ‖x+A-A*V-y‖ = ‖A*(1-V)‖ := by
  intro y
  have c : ‖-(A*V*W)‖ = T := by rw [norm_neg,norm_mul,norm_mul,a,v,w,mul_one,mul_one]
  have d : ‖A*W‖ = T := by rw [norm_mul,a,w,mul_one]
  have e : x+A- -(A*V*W) = y+A*(W+V) := by dsimp [y]; ring
  have b := abs_norm_sub_norm_le (x+A) (-(A*V*W))
  rw [c,e] at b
  have cost : ‖A*(W+V)‖ ≤ T*(h/2) := by
    rw [norm_mul,a]
    exact mul_le_mul_of_nonneg_left anti (a ▸ norm_nonneg A)
  have g := abs_norm_sub_norm_le (x+A-A*V+A*V*W) (A*W)
  rw [d] at g
  refine ⟨by unfold offset; dsimp [y]; ring,
    b.trans ((norm_add_le _ _).trans (add_le_add le_rfl cost)),g,?_⟩
  rw [show x+A-A*V-y=A*(1-V)*W by dsimp [y]; ring,norm_mul,w,mul_one]

end RegularDissection.Frame.Direct
