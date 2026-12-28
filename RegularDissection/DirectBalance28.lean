import RegularDissection.DirectTrace28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

def gradient (U V : ℤ → ℂ → ℝ) (a : ℤ) (x : ℂ) :=
  U a x - V a (x+ray G.z G.t a)

/-- Testing against arbitrary vertex functions gives the signed change
of the two rows and zero change of every column, without any injectivity
or simplicity hypothesis on the walk. -/
theorem balance {U V : ℤ → ℂ → ℝ}
    (hu : ∀ a b : ℤ, (G.p:ℤ) ∣ b-a → U b=U a)
    (hv : ∀ a b : ℤ, (G.q:ℤ) ∣ b-a → V b=V a)
    {i j : ℤ} {P : Script} {x y : ℂ} (h : G.Runs i P j x y) :
    G.flux (G.gradient U V) P j x = U i x-U i y := by
  induction P generalizing j x y with
  | empty =>
    rw [Runs] at h
    rw [flux,h,sub_self]
  | quad e f g l =>
    obtain ⟨⟨du,dv,dw,dz,dy⟩,a,m,b,u,v,w,z⟩ := h
    obtain ⟨r,s⟩ := G.align u v w z
    rw [flux,r,s]
    simp only [gradient,← u.2.2,← v.2.2,← w.2.2,← z.2.2,
      hu _ _ du,hv _ _ dv,hu _ _ dw,hv _ _ dz,hu _ _ dy]
    ring
  | back P ih =>
    rw [Runs] at h
    rw [flux,show x-G.net P j=y from sub_eq_iff_eq_add.mpr (G.ends h).symm,ih h,neg_sub]
  | thenDo P Q ih jk =>
    obtain ⟨m,u,v⟩ := h
    rw [flux,G.ends u,ih u,jk v,sub_add_sub_cancel]
  | shift d P ih =>
    rw [Runs] at h
    exact ih h

end RegularDissection.Frame.Direct.Diagram
