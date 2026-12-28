import RegularDissection.SevenOrbit
import RegularDissection.SevenShape

noncomputable section
open Pentagon Filter
open scoped ComplexConjugate
namespace RegularDissection.Seven
open Glide Unified
variable {r : Circle} {Q : List Tr}

/-- Rotation, optional conjugation, and an initial real translation. -/
def act (r : ℂ) (k : ℕ) (e : Bool) (d : ℕ) (z : ℂ) :=
  r^k * (if e then conj (z+d) else z+d)

def motion (r : Circle) (k : ℕ) (e : Bool) (d : ℕ) : Motion :=
  Batch.rigid r 0 0 ^ k * (Fan.mirror e * Batch.rigid 1 0 d)

def sigma (e : Bool) : ℝ := if e then -1 else 1

theorem motion_eq (r : Circle) (k : ℕ) (e : Bool) (d : ℕ) (z : ℂ) :
    motion r k e d (complexToPlane z) = complexToPlane (act r k e d z) := by
  rw [motion,IsometryEquiv.mul_apply,IsometryEquiv.mul_apply,Batch.rigid_apply,
    Circle.coe_one,sub_zero,one_mul]
  cases e
  · change (Batch.rigid r 0 0 ^ k) (complexToPlane _) = _
    rw [Batch.rigid_pow,sub_zero,add_zero]
    rfl
  · change (Batch.rigid r 0 0 ^ k) (reflectIsometry (complexToPlane _)) = _
    rw [reflectIsometry_complex,Batch.rigid_pow,sub_zero,add_zero]
    rfl

theorem rotate_side (r : Circle) (k : ℕ) (a b c : ℂ) :
    side ((r:ℂ)^k*a) ((r:ℂ)^k*b) ((r:ℂ)^k*c) = side a b c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,mul_assoc,mul_assoc,multiplies,unit_length,one_mul,ih]

theorem act_side (r : Circle) (k : ℕ) (e : Bool) (d : ℕ) :
    SideMap (act r k e d) (sigma e) := by
  intro a b c
  rw [act,act,act,rotate_side]
  cases e
  · simp [sigma,side]
  · simp [sigma,side,area]
    ring

theorem moved_piece {f : Seed → V} (h : positive r Q)
    (j k : ℕ) (e : Bool) (d : ℕ) (hf : ∀ x, val r (f x) = act r k e d (pt r x)) :
    ∀ᶠ p in residual Plane,
    trace r (pull (rot r j) (crossing (complexToPlane.symm p))) (Q.flatMap (triangle f)) =
      sign (sigma e) * (2 * (mass r Q ((motion r (3*j+k) e d).symm p):ℤ)) := by
  apply moved h _ (motion_eq r (3*j+k) e d) (act_side r (3*j+k) e d)
    (by cases e <;> norm_num [sigma])
  intro x
  rw [hf,rot,act,act,pow_add,← pow_mul,mul_assoc]

theorem base_eq (r : ℂ) (x : Seed) : val r (base x) = act r 0 false 0 (pt r x) := by
  simp [pt,val,base,act]

theorem once_eq (r : Circle) (x : Seed) : val r (once x) = act r 1 false 0 (pt r x) := by
  simp [pt,val,once,act]
  have hh : (r:ℂ)*conj (r:ℂ) = 1 := unit_star r
  linear_combination (-(x.a:ℂ)*conj (r:ℂ)-x.b)*hh

theorem twice_eq (r : Circle) (x : Seed) : val r (twice x) = act r 2 false 0 (pt r x) := by
  simp [pt,val,twice,act]
  have hh : (r:ℂ)*conj (r:ℂ) = 1 := unit_star r
  linear_combination (-(x.a:ℂ)*((r:ℂ)*conj (r:ℂ)+1)-x.b*(r:ℂ))*hh

theorem plus_eq (r : ℂ) (x : Seed) : val r (plus x) = act r 0 false 2 (pt r x) := by
  simp [pt,val,plus,act]
  ring

theorem flip_eq (r : Circle) (x : Seed) : val r (flip x) = act r 1 true 2 (pt r x) := by
  simp [pt,val,flip,act,map_ofNat]
  have hh : (r:ℂ)*conj (r:ℂ) = 1 := unit_star r
  linear_combination (-(x.e:ℂ)*conj (r:ℂ)-x.d)*hh

end RegularDissection.Seven
