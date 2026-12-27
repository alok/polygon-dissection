import RegularDissection.ResidueMotions

/-! Choose one representative in either orientation. Its contribution
at the translated end retains exactly the residue of the chosen rotation. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Residues
variable {a n : ℕ} {p : Weight}

def branch (e : Bool) (j : Fin n) (p : Weight) :=
  if e then reflect (turn j p) else turn j p

def step (A : Plane) (e : Bool) (j : Fin n) :=
  spin j (if e then reflectLinear A else A)

theorem branch_rule (h : HasRule p) (e : Bool) (j : Fin n) : HasRule (branch e j p) := by
  cases e
  · exact h.turn j
  exact (h.turn j).reflect

theorem translated (a : ℕ) (A : Plane) (e : Bool) (j : Fin n) (p : Weight) :
    dihedralSum a (shift A (branch e j p)) = dihedralSum a (turn j (shift (step A e j) p)) := by
  have ht (B : Plane) : shift B (turn j p) = turn j (shift (spin j B) p) := by
    simpa using shift_turn p j B 1
  cases e
  · exact congrArg (dihedralSum a) (ht A)
  have hr : shift A (reflect (turn j p)) = reflect (shift (reflectLinear A) (turn j p)) := by
    simpa using shift_reflect (turn j p) A 1
  change dihedralSum a (shift A (reflect (turn j p))) = _
  rw [hr,dihedralSum_reflect,ht]
  rfl

variable [NeZero n]

theorem cyclic_pair (j : Bool → Fin n) (p : Weight) :
    (∑ e, total (cyclic n) (branch e (j e) p)) = dihedralSum n p := by
  rw [Fintype.sum_bool,cyclic_total,cyclic_total]
  change rotations n (reflect (turn (j true) p)) + rotations n (turn (j false) p) = _
  rw [reflect_turn,rotations_turn,rotations_turn,add_comm,dihedralSum]

theorem dihedral_single (e : Bool) (j : Fin n) (p : Weight) :
    total (@around n) (branch e j p) = dihedralSum n p := by
  rw [around_sum]
  cases e <;> simp [branch]

end RegularDissection.Residues
