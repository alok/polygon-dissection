import RegularDissection.ResiduePatterns

/-! Two lists of motions and synchronized transfers between them.
The lists need not be groups, and the transfers can reverse orientation. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Common
open Unified
variable {α β τ : Type*} [Fintype α] [Fintype β] [Fintype τ] {n a : ℕ}

def family (F : α → Motion) (G : β → Motion) (T : τ → Motion) :
    α ⊕ (τ × β) → Motion
  | .inl i => F i
  | .inr (j,h) => (T j).trans (G h)

def pull (T : Motion) (w : Weight) : Weight := fun x => w (T.symm x)

def after (G : β → Motion) (T : τ → Motion) (w : Weight) :=
  ∑ j, total G (pull (T j) w)

theorem count (F : α → Motion) (G : β → Motion) (T : τ → Motion) (w : Weight) :
    total (family F G T) w = total F w + after G T w := by
  funext x
  rw [total,Fintype.sum_sum_type,Fintype.sum_prod_type,Pi.add_apply,after,Finset.sum_apply]
  rfl

omit [Fintype α] [Fintype τ] in
theorem residues (F : α → Motion) (A : τ → Plane) :
    family F (@around a) (translations A) = Residues.motions a F A := by
  funext i
  cases i <;> rfl

theorem rays (n s : ℕ) (A : Plane) :
    family (@around n) (Residues.cyclic n) (offsets s A) = Tri.rays n s A := by
  funext i
  cases i <;> rfl

theorem arms (n s : ℕ) (A : Plane) :
    family (Residues.cyclic n) (@around n) (offsets s A) = armMotions n s A := by
  funext i
  cases i <;> rfl

theorem two (a : ℕ) (T : Motion) (w : Weight) :
    total (family (@around a) (@around a) (fun _ : Unit => T)) w =
      total (full a (ends T)) w := by
  rw [count,after,Fintype.sum_unique,around_sum,around_sum,full_total]
  have he : total (ends T) w = w + pull T w := by
    funext x
    rw [total,Fintype.sum_bool,add_comm]
    rfl
  rw [he,dihedralSum_add]

end RegularDissection.Common
