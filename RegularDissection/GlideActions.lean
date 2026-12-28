import RegularDissection.CrossImages
import RegularDissection.GlideAnnulus
import RegularDissection.BatchRigid

noncomputable section
open Set Pentagon Filter Function
open scoped ComplexConjugate
namespace RegularDissection.Glide
open Unified
variable {r : Circle}

theorem unit_length (r : Circle) : (r:ℂ).re^2 + (r:ℂ).im^2 = 1 := by
  have h : Complex.normSq (r:ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow]
  simpa only [Complex.normSq_apply,sq] using h

theorem unit_star (r : Circle) : (r:ℂ)*star (r:ℂ) = 1 := by
  change (r:ℂ)*conj (r:ℂ) = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow,Complex.ofReal_one]

theorem multiplies (r : ℂ) (a b c : ℂ) :
    side (r*a) (r*b) (r*c) = (r.re^2+r.im^2)*side a b c := by
  rw [side,← mul_sub,← mul_sub,side]
  simp only [area,Complex.mul_re,Complex.mul_im]
  ring

theorem step_side (r : Circle) (u : ℝ) : SideMap (step r u) (-1) := by
  intro a b c
  have h (x y z t : ℂ) : side (x+t) (y+t) (z+t) = side x y z := by
    simp only [side,add_sub_add_right_eq_sub]
  rw [step,step,step,h,multiplies,unit_length,one_mul]
  simp only [side,area,mirror,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

def action (r : Circle) (s j k i : ℕ) (z : ℂ) :=
  (turn r)^[k] (addAt j ((step r (amount s))^[i] z))

theorem action_side (r : Circle) (s j k i : ℕ) :
    SideMap (action r s j k i) ((-1:ℝ)^i) := by
  have h (a b c : ℂ) : side ((step r (amount s))^[i] a)
      ((step r (amount s))^[i] b) ((step r (amount s))^[i] c) = (-1:ℝ)^i*side a b c := by
    induction i with
    | zero => simp
    | succ l ih =>
      rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',
        step_side r (amount s),ih,pow_succ',mul_assoc]
  intro a b c
  unfold action
  induction k with
  | zero =>
    simp only [iterate_zero_apply,addAt]
    simpa only [side,add_sub_add_left_eq_sub] using h a b c
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',turn,turn,turn,
      multiplies,unit_length,one_mul,ih]

def isoglide (r : Circle) (s : ℕ) : Motion :=
  Batch.rigid (-r) 0 ((r:ℂ)+(amount s:ℂ)*(1-r)) * reflectIsometry

def place (r : Circle) (s j k i : ℕ) : Motion :=
  Batch.rigid r 0 0 ^ k * (Batch.rigid 1 0 j * isoglide r s ^ i)

theorem place_apply (r : Circle) (s j k i : ℕ) (z : ℂ) :
    place r s j k i (complexToPlane z) = complexToPlane (action r s j k i z) := by
  have h : (isoglide r s ^ i) (complexToPlane z) =
      complexToPlane ((step r (amount s))^[i] z) := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ',IsometryEquiv.mul_apply,ih,iterate_succ_apply']
      rw [isoglide,IsometryEquiv.mul_apply,reflectIsometry_complex,Batch.rigid_apply]
      simp only [Circle.coe_neg,step,mirror]
      congr 1
      ring
  rw [place,IsometryEquiv.mul_apply,IsometryEquiv.mul_apply,h,Batch.rigid_apply,
    Batch.rigid_pow,action,power_turn,addAt,Circle.coe_one,one_mul,sub_zero,sub_zero,add_zero,
    add_comm _ (j:ℂ)]

end RegularDissection.Glide
