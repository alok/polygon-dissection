import RegularDissection.LowerOdd
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Any three distinct points of a sphere yield two independent differences. -/
open scoped RealInnerProductSpace
namespace RegularDissection.Matching
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

private theorem two_chords {z u v : A} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (hu' : ‖z+u‖ = ‖z‖) (hv' : ‖z+v‖ = ‖z‖) {p q : ℝ}
    (h : p • u = q • v) : p = 0 ∧ q = 0 := by
  by_cases hp : p = 0
  · rw [hp,zero_smul] at h
    exact ⟨hp,(smul_eq_zero.mp h.symm).resolve_right hv⟩
  let t := p⁻¹ * q
  have ht : u = t • v := by rw [show t = p⁻¹*q from rfl, mul_smul,← h,inv_smul_smul₀ hp]
  have h₁ : t ≠ 1 := fun e => hne (by rw [ht,e,one_smul])
  have h₀ : t ≠ 0 := fun e => hu (by rw [ht,e,zero_smul])
  have h₂ := norm_add_sq_real z u
  rw [hu',ht,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h₂
  have h₃ := norm_add_sq_real z v
  rw [hv'] at h₃
  apply False.elim
  apply (mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr h₁)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)))
  linear_combination -h₂ + t*h₃

theorem sphere_independent {x y z : A} (hx : x ≠ z) (hy : y ≠ z)
    (he : x ≠ y) (h₁ : ‖x‖ = ‖z‖) (h₂ : ‖y‖ = ‖z‖) :
    Independent (x-z) (y-z) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change i • (x-z) + j • (y-z) = k • (x-z) + l • (y-z) at h
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ] at h
  have hh : ((i:ℝ) - k) • (x-z) = ((l:ℝ) - j) • (y-z) := by
    rw [sub_smul,sub_smul,sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  obtain ⟨h₃,h₄⟩ := two_chords (z := z) (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
    (fun e => he (sub_left_injective e)) (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]) hh
  exact Prod.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h₃))
    (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h₄).symm)

end RegularDissection.Matching
