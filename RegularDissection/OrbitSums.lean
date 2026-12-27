import RegularDissection.Counting
import OddFour.Turn

/-! Multiplicities of rotation and dihedral orbits. -/

noncomputable section
open Set Pentagon Filter
open OddFour (Flat Rule root reflect_complex)
open scoped ComplexConjugate

namespace RegularDissection
variable {n : ℕ}

def shift (v : Plane) (p : Weight) : Weight := fun x => p (x-v)
def turn (i : Fin n) (p : Weight) : Weight := fun x => p (spin i x)
def reflect (p : Weight) : Weight := fun x => p (reflectIsometry x)

def rotations (n : ℕ) (p : Weight) : Weight := fun x => ∑ i : Fin n, p (spin i x)
def dihedralSum (n : ℕ) (p : Weight) : Weight := rotations n p + rotations n (reflect p)

namespace HasRule
variable {p : Weight}

theorem shift (hp : HasRule p) (v : Plane) : HasRule (shift v p) := by
  apply (Rule.comp hp (Flat.id.sub (Flat.const (complexToPlane.symm v)))).congr
  intro z
  simp only [RegularDissection.shift, map_sub, LinearIsometryEquiv.apply_symm_apply]

theorem turn (hp : HasRule p) (i : Fin n) : HasRule (turn i p) := by
  apply (Rule.comp hp (Flat.id.mul (root n ^ i.val))).congr
  intro z
  rw [RegularDissection.turn, spin_complex]

theorem reflect (hp : HasRule p) : HasRule (reflect p) := by
  apply (Rule.comp hp Flat.star).congr
  intro z
  rw [RegularDissection.reflect, reflect_complex]

end HasRule

variable (n) (p q : Weight)
theorem rotations_add : rotations n (p+q) = rotations n p + rotations n q := by
  funext x
  simp only [rotations, Pi.add_apply, Finset.sum_add_distrib]

theorem shift_add (v : Plane) : shift v (p+q) = shift v p + shift v q := rfl

theorem dihedralSum_add : dihedralSum n (p+q) = dihedralSum n p + dihedralSum n q := by
  change rotations n (p+q) + rotations n (reflect p + reflect q) = _
  rw [rotations_add, rotations_add, dihedralSum, dihedralSum]
  ac_rfl

@[simp] theorem dihedralSum_reflect : dihedralSum n (reflect p) = dihedralSum n p := by
  have he : reflect (reflect p) = p := by funext x; simp [reflect, reflectIsometry_involutive]
  rw [dihedralSum, he, add_comm, dihedralSum]

variable {n} [NeZero n]

@[simp] theorem rotations_turn (i : Fin n) : rotations n (turn i p) = rotations n p := by
  funext x
  simp only [rotations, turn, ← spin_add]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => p (spin j x))

theorem reflect_turn (i : Fin n) : reflect (turn i p) = turn (-i) (reflect p) := by
  funext x
  simp [turn, reflect, reflect_spin]

@[simp] theorem dihedralSum_turn (i : Fin n) : dihedralSum n (turn i p) = dihedralSum n p := by
  rw [dihedralSum, reflect_turn, rotations_turn, rotations_turn, dihedralSum]

end RegularDissection
