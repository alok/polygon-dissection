import RegularDissection.GlideActions
import RegularDissection.Scale
import RegularDissection.Counting

noncomputable section
open Set Pentagon Filter
open OddFour (alpha root polygon)
open OddFour.Triangle (region)
namespace RegularDissection.Glide
variable {n : ℕ}

theorem sector (hn : 3 ≤ n) (i : Fin n) :
    position i '' Fan.triangle n = face 0 (root n ^ i.val) (root n ^ (i.val+1)) := by
  let L := (spin i).trans (linearRotate (-alpha n)).symm
  have h (z : ℂ) : L (linearRotate (-alpha n) (complexToPlane z)) =
      complexToPlane (root n ^ i.val * z) := by
    rw [← spin_complex]
    unfold L
    rw [LinearIsometryEquiv.trans_apply,spin_commute,LinearIsometryEquiv.symm_apply_apply]
  have a : linearRotate (-alpha n) (complexToPlane 1) = Fan.lower n := by
    apply Plane.ext <;> simp [Fan.lower,Fan.right,Fan.height]
  have b : linearRotate (-alpha n) (complexToPlane (root n)) = Fan.upper n := by
    let e : Fin n := ⟨1,by omega⟩
    have he : spin e (complexToPlane 1) = complexToPlane (root n) := by
      rw [spin_complex,mul_one,show e.val = 1 by rfl,pow_one]
    rw [← he,spin,linearRotate_add,show -alpha n + 2*Real.pi*(e.val:ℝ)/n = alpha n by
      simp only [e,Nat.cast_one,alpha]; ring]
    apply Plane.ext <;> simp [Fan.upper,Fan.right,Fan.height]
  have c (x y z : Plane) : L '' region x y z = region (L x) (L y) (L z) := by
    let f := L.toLinearEquiv.toLinearMap
    change f '' convexHull ℝ {x,y,z} = _
    rw [LinearMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton]
    rfl
  change L '' region 0 (Fan.lower n) (Fan.upper n) = _
  rw [c,← a,← b,h,h,mul_one,← pow_succ,face,map_zero,map_zero]

theorem positive_wedge (hn : 3 ≤ n) : 0 < side 0 1 (root n) := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₂ : 2 < (n:ℝ) := by exact_mod_cast (by omega : 2 < n)
  have h : 0 < (root n).im := by
    rw [← pow_one (root n),OddFour.root_pow,Complex.exp_ofReal_mul_I_im]
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [Nat.cast_one,mul_one,div_lt_iff₀ h₀]
      nlinarith [Real.pi_pos]
  rw [side_cycle]
  simpa [side,area] using h

theorem wedge (hn : 3 ≤ n) (k : ℕ) :
    0 < side 0 (root n^k) (root n^(k+1)) := by
  have hr : 0 < (root n^k).re^2 + (root n^k).im^2 := by
    have ht : ‖root n ^ k‖ = 1 := by
      rw [OddFour.root_pow,Complex.norm_exp_ofReal_mul_I]
    have ht' := Complex.normSq_eq_norm_sq (root n ^ k)
    rw [ht,one_pow,Complex.normSq_apply,← sq,← sq] at ht'
    exact ht'.symm ▸ zero_lt_one
  have he := mul_pos hr (positive_wedge hn)
  rw [← multiplies] at he
  simpa only [mul_zero,mul_one,pow_succ] using he

end RegularDissection.Glide
