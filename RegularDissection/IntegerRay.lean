import RegularDissection.DirectionCriterion

/-! A unit ray with angle an integer multiple of π/n. -/
noncomputable section
open Pentagon
open OddFour (alpha vertex)
namespace RegularDissection.Blocks
variable {n : ℕ} [NeZero n]

def ray (n : ℕ) (z : ℤ) : Plane := linearRotate (z * alpha n) !₂[1,0]

namespace ray

omit [NeZero n] in
theorem xy (z : ℤ) : ray n z = !₂[Real.cos (z * alpha n),Real.sin (z * alpha n)] := by
  apply Pentagon.Plane.ext <;> simp [ray]

omit [NeZero n] in
theorem vertex_eq (i : Fin n) : ray n (2*i.val) = vertex n i := by
  have h : ((2*(i.val:ℤ):ℤ):ℝ) * alpha n = 2 * Real.pi * i.val / n := by
    unfold alpha; push_cast; ring
  rw [xy,h,vertex]

omit [NeZero n] in
theorem move_angle (k z : ℤ) : linearRotate (k * alpha n) (ray n z) = ray n (k+z) := by
  rw [ray,ray,linearRotate_add,Int.cast_add,add_mul]

omit [NeZero n] in
theorem rotate (i : Fin n) (z : ℤ) : spin i (ray n z) = ray n (2*i.val + z) := by
  rw [spin,← move_angle]
  have he : ((2*(i.val:ℤ):ℤ):ℝ) * alpha n = 2 * Real.pi * i.val / n := by
    unfold alpha; push_cast; ring
  rw [he]

theorem unrotate (i : Fin n) (z : ℤ) : spin (-i) (ray n z) = ray n (z - 2*i.val) := by
  apply (spin i).injective
  rw [spin_spin_neg,rotate,add_sub_cancel]

omit [NeZero n] in
theorem flip (z : ℤ) : reflectLinear (ray n z) = ray n (-z) := by
  change reflectIsometry _ = _
  apply Pentagon.Plane.ext <;> simp [xy]

theorem pi : (n:ℝ) * alpha n = Real.pi := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold alpha; field_simp

theorem minus (z : ℤ) : ray n (z+n) = -ray n z := by
  rw [xy,xy,Int.cast_add,Int.cast_natCast,add_mul,pi,Real.sin_add_pi,Real.cos_add_pi]
  apply Pentagon.Plane.ext <;> simp

theorem congr {z t : ℤ} (h : z ≡ t [ZMOD 2*n]) : ray n z = ray n t := by
  obtain ⟨k,rfl⟩ := Int.modEq_iff_add_fac.mp h
  have e : ((z+2*n*k:ℤ):ℝ) * alpha n = z * alpha n + k * (2 * Real.pi) := by
    push_cast
    rw [← pi (n := n)]
    ring
  rw [xy,xy,e,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]

theorem injective {z t : ℤ} (h : ray n z = ray n t) : z ≡ t [ZMOD 2*n] := by
  have he := congrArg (linearRotate ((-z:ℤ)*alpha n)) h
  rw [move_angle,move_angle,neg_add_cancel] at he
  have hc := congrArg (fun x : Plane => x 0) he.symm
  simp only [xy,plane_vec_zero,Int.cast_zero,zero_mul,Real.cos_zero] at hc
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hc
  refine Int.modEq_iff_dvd.mpr ⟨k,?_⟩
  have hp : 0 < alpha n := by have := NeZero.ne n; unfold alpha; positivity
  have hz : ((t:ℝ)-z) = 2*n*k := by
    apply mul_right_cancel₀ hp.ne'
    push_cast at hk
    rw [← pi (n := n)] at hk
    linarith
  exact_mod_cast hz

omit [NeZero n] in
theorem nonzero (z : ℤ) : ray n z ≠ 0 := by
  unfold ray
  intro h
  have h₀ := (linearRotate (z * alpha n)).injective (h.trans (map_zero _).symm)
  have he := congrArg (fun x : Plane => x 0) h₀
  simp at he

end ray
end RegularDissection.Blocks
