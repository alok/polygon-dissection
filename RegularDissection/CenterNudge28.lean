import RegularDissection.CenterFan28
noncomputable section
namespace RegularDissection.Frame.Center
variable {I : Type*} {E : I → I → ℂ → Prop} {d b R : ℝ}

/-- Visit a common neighbouring layer and come back. Translates of
    the two-step walk are needed only within 2d of its base. -/
theorem Fan.nudge (F : Fan E d b) (fit : Fits d b R) (i : I) (x : ℂ) :
    ∃ t : ℂ, (‖x‖ ≤ R-d → t = 0) ∧ ‖t‖ ≤ 2*d ∧
      (‖x‖ ≤ R+d/4 → ∀ y : ℂ, ‖y-x‖ ≤ d → ‖y‖ ≤ R+d/4 → ‖y+t‖ ≤ R) ∧
      (∀ y : ℂ, ‖y-x‖ ≤ 2*d → ‖y‖ ≤ R → ‖y+t‖ ≤ R ∧ Path E R i y i (y+t)) := by
  have hd := F.pos
  by_cases h : ‖x‖ ≤ R-d ∨ R+d/4 < ‖x‖
  · refine ⟨0,fun _ => rfl,by rw [norm_zero]; linarith,?_,?_⟩
    · intro hx y hy _
      rw [add_zero]
      linarith only [norm_sub_norm_le y x,h.resolve_right (not_lt.mpr hx),hy]
    intro y _ hy
    rw [add_zero]
    exact ⟨hy,.stay hy⟩
  push Not at h
  have far : 2*d ≤ ‖x‖ := by rcases fit with f|f <;> linarith [f.2,h.1]
  have hp : 0 < ‖x‖ := by linarith
  let l := d/‖x‖
  have lp : 0 ≤ l := div_nonneg hd.le hp.le
  have ld : l*‖x‖ = d := div_mul_cancel₀ _ hp.ne'
  have l2 : 2*l ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [ld,far]
  obtain ⟨loss,strong⟩ := fit.loss hd lp (by
    linarith only [ld,mul_le_mul_of_nonneg_left h.2 lp])
  obtain ⟨j,round⟩ := F.round i
  have eq : ‖l • x‖ = d := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg lp,ld]
  obtain ⟨u,hu,ru⟩ := round (-(l • x)) (by rw [norm_neg,eq])
  obtain ⟨v,hv,rv⟩ := round (l • x) eq
  rw [sub_neg_eq_add] at ru
  have both : ‖u-v+(2*l) • x‖ ≤ 2*b := by
    rw [two_mul,add_smul,show u-v+(l • x+l • x)=(u+l • x)-(v-l • x) by abel]
    linarith only [ru,rv,norm_sub_le (u+l • x) (v-l • x)]
  refine ⟨u-v,fun a => (h.1.not_ge a).elim,?_,?_,?_⟩
  · linarith only [F.bounded _ _ _ hu,F.bounded _ _ _ hv,norm_sub_le u v]
  · intro _ y hy yy
    linarith only [projected (by positivity) l2 both yy hy,strong,hd]
  intro y hy yy
  have a1 : ‖y+u‖ ≤ R := by
    linarith only [projected lp (by linarith) ru yy hy,loss]
  have a2 : ‖y+(u-v)‖ ≤ R := by
    linarith only [projected (by positivity) l2 both yy hy,loss]
  have f : Path E R i y j (y+u) := .go yy a1 (by simpa using hu)
  have r : Path E R i (y+(u-v)) j (y+u) := .go a2 a1 (by
    rwa [show y+u-(y+(u-v))=v by abel])
  exact ⟨a2,f.join r.rev⟩

end RegularDissection.Frame.Center
