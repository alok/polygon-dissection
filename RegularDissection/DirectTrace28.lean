import RegularDissection.DirectScript28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

def delta (j e f : ℤ) := ray G.z G.t (j+e)-ray G.z G.t (j+f)
def net : Script → ℤ → ℂ
  | .empty, _ => 0
  | .quad e f g l, j => G.delta j e f + G.delta j g l
  | .back P, j => -net P j
  | .thenDo P Q, j => net P j + net Q j
  | .shift d P, j => net P (j+d)

/-- Test a signed contribution against a function of the physical edge.
The point argument is always its *source*, including on reverse visits. -/
def flux (F : ℤ → ℂ → ℝ) : Script → ℤ → ℂ → ℝ
  | .empty, _, _ => 0
  | .quad e f g l, j, x =>
    F (j+e) x - F (j+f) (x+G.delta j e f) + F (j+g) (x+G.delta j e f)
       - F (j+l) (x+(G.delta j e f+G.delta j g l))
  | .back P, j, x => -flux F P j (x-G.net P j)
  | .thenDo P Q, j, x => flux F P j x + flux F Q j (x+G.net P j)
  | .shift d P, j, x => flux F P (j+d) x

theorem align {j e f g l : ℤ} {x y a b m : ℂ}
    (a₁ : G.edge (j+e) x a) (a₂ : G.edge (j+f) m a)
    (b₁ : G.edge (j+g) m b) (b₂ : G.edge (j+l) y b) :
    x+G.delta j e f=m ∧ x+(G.delta j e f+G.delta j g l)=y := by
  have r := a₁.2.2.symm.trans a₂.2.2
  have s := b₁.2.2.symm.trans b₂.2.2
  have h : x+G.delta j e f=m := by
    rw [delta,← add_sub_assoc,r,add_sub_cancel_right]
  exact ⟨h,by rw [← add_assoc,h,delta,← add_sub_assoc,s,add_sub_cancel_right]⟩

theorem ends {i j : ℤ} {P : Script} {x y : ℂ} (h : G.Runs i P j x y) :
    x+G.net P j=y := by
  induction P generalizing j x y with
  | empty => rw [Runs] at h; rwa [net,add_zero]
  | quad e f g l =>
    obtain ⟨_,a,m,b,u,v,w,z⟩ := h
    exact (G.align u v w z).2
  | back P ih =>
    rw [Runs] at h
    rw [net,← sub_eq_add_neg,sub_eq_iff_eq_add]
    exact (ih h).symm
  | thenDo P Q ih jk =>
    obtain ⟨m,u,v⟩ := h
    rw [net,← add_assoc,ih u,jk v]
  | shift d P ih =>
    rw [Runs] at h
    exact ih h

theorem supported {F : ℤ → ℂ → ℝ} (vanish : ∀ a x y, G.edge a x y → F a x = 0)
    {i j : ℤ} {P : Script} {x y : ℂ} (h : G.Runs i P j x y) : G.flux F P j x=0 := by
  induction P generalizing j x y with
  | empty => rfl
  | quad e f g l =>
    obtain ⟨_,a,m,b,u,v,w,z⟩ := h
    obtain ⟨r,s⟩ := G.align u v w z
    rw [flux,r,s,vanish _ _ _ u,vanish _ _ _ v,vanish _ _ _ w,vanish _ _ _ z]
    ring
  | back P ih =>
    rw [Runs] at h
    rw [flux,show x-G.net P j=y from sub_eq_iff_eq_add.mpr (G.ends h).symm,ih h,neg_zero]
  | thenDo P Q ih jk =>
    obtain ⟨m,u,v⟩ := h
    rw [flux,G.ends u,ih u,jk v,add_zero]
  | shift d P ih =>
    rw [Runs] at h
    exact ih h

end RegularDissection.Frame.Direct.Diagram
