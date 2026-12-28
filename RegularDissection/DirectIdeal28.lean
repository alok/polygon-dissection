import RegularDissection.ArcAngle28
import Mathlib.Tactic.LinearCombination

open Complex
noncomputable section
namespace RegularDissection.Frame.Direct

def offset (A V W : ℂ) := A*(1-V)*(1-W)

/-- The ideal four-edge displacement without inverse trigonometric functions.
Zero displacement needs no separate choice of direction. -/
theorem ideal {T : ℝ} (hT : 1 ≤ T) {u : ℂ} (hu : ‖u‖ ≤ 1.02) :
    ∃ A V : ℂ, ‖A‖ = T ∧ ‖V‖ = 1 ∧ 1.92 ≤ ‖1+V‖ ∧ offset A V (-V) = u := by
  have tp : 0 < T := by linarith
  let s := ‖u‖/(2*T)
  have sp : 0 ≤ s := by unfold s; positivity
  have su : s ≤ 0.51 := (div_le_iff₀ (by positivity : 0 < 2*T)).mpr (by linarith)
  have st : s*(2*T) = ‖u‖ := div_mul_cancel₀ _ (by positivity : 2*T ≠ 0)
  let c := Real.sqrt (1-s^2)
  have cp : 0 ≤ c := Real.sqrt_nonneg _
  have c2 : c^2 = 1-s^2 := Real.sq_sqrt (by nlinarith)
  have cl : 0.86 ≤ c := by nlinarith
  let U : ℂ := ⟨c,s⟩
  let V : ℂ := ⟨c,-s⟩
  have e : U*V=1 := by
    apply Complex.ext <;> simp [U,V] <;> nlinarith
  have norm_sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    linarith only [Complex.sq_norm_sub_sq_re z]
  have un : ‖U‖ = 1 := by
    have h := norm_sq U
    change ‖U‖^2 = c^2+s^2 at h
    nlinarith [norm_nonneg U]
  have vn : ‖V‖ = 1 := by
    have h := norm_sq V
    change ‖V‖^2 = c^2+(-s)^2 at h
    nlinarith [norm_nonneg V]
  have long : 1.92 ≤ ‖1+V‖ := by
    have h := norm_sq (1+V)
    simp only [V,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im] at h
    nlinarith [norm_nonneg (1+V)]
  let d := exp (u.arg*I)
  have nd : ‖d‖ = 1 := norm_exp_ofReal_mul_I _
  have du : (‖u‖:ℂ)*d = u := norm_mul_exp_arg_mul_I u
  refine ⟨d*T*(-I)*U,V,?_,vn,long,?_⟩
  · simp [nd,un,abs_of_pos tp]
  have diff : U-V = 2*(s:ℂ)*I := by apply Complex.ext <;> simp [U,V]; ring
  have sc : (s:ℂ)*(2*T) = (‖u‖:ℂ) := by exact_mod_cast st
  have core : U*(1-V)*(1- -V) = U-V := by
    linear_combination -V * e
  unfold offset
  calc
    _ = d*T*(-I)*(U*(1-V)*(1- -V)) := by ring
    _ = (s:ℂ)*(2*T)*d := by rw [core,diff]; linear_combination -2*d*T*s * I_sq
    _ = u := by rw [sc,du]

end RegularDissection.Frame.Direct
