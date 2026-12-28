import RegularDissection.DirectSnap28
open scoped ComplexConjugate
noncomputable section
namespace RegularDissection.Frame.Direct

theorem subtract_one_sq (w : ℂ) : ‖1-w‖^2=1+‖w‖^2-2*w.re := by
  have h := Complex.sq_norm_sub_sq_re (1-w)
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at h
  linarith only [h,Complex.sq_norm_sub_sq_re w]

/-- Pick a chord of length a in [0,2]. The unit factor can always
be taken in the same quadrant, including at the endpoints. -/
theorem factor {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) :
    ∃ X : ℂ, ‖X‖ = 1 ∧ X.re = a/2 ∧ 0 ≤ X.im ∧ ‖1-a*X‖=1 := by
  let X : ℂ := ⟨a/2,Real.sqrt (1-(a/2)^2)⟩
  have r : X.re = a/2 := rfl
  have j : 0 ≤ X.im := Real.sqrt_nonneg _
  have s : X.im^2 = 1-(a/2)^2 := Real.sq_sqrt (by nlinarith)
  have n : ‖X‖=1 := by
    have t := Complex.sq_norm_sub_sq_re X
    rw [r,s] at t
    nlinarith [norm_nonneg X]
  refine ⟨X,n,r,j,?_⟩
  have t := subtract_one_sq (a*X)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,n,mul_one,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,r] at t
  nlinarith only [t,norm_nonneg (1-a*X)]

/-- Both chords use the same sign. This removes the acute-angle
restriction and supplies the two margins of the first target. -/
theorem radial_sq {a b : ℝ} {X Y : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (nx : ‖X‖=1) (ny : ‖Y‖=1) (rx : X.re=a/2) (ry : Y.re=b/2)
    (ix : 0 ≤ X.im) (iy : 0 ≤ Y.im) :
    1 ≤ ‖1-(a*b:ℝ)*(X*Y)‖^2 ∧ ‖1-(a*b:ℝ)*(X*Y)‖^2 ≤ 1+2*(a*b) := by
  have m : 0 ≤ (X*conj Y).re := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,rx,ry,mul_neg,sub_neg_eq_add]
    positivity
  have n := Complex.re_le_norm (X*conj Y)
  rw [norm_mul,Complex.norm_conj,nx,ny,one_mul] at n
  have p : ‖1-(a*b:ℝ)*(X*Y)‖^2 = 1+2*(a*b)*(X*conj Y).re := by
    rw [subtract_one_sq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ha hb),norm_mul,nx,ny,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,rx,ry]
    ring
  rw [p]
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl
    (mul_le_of_le_one_right (by positivity) n)⟩

end RegularDissection.Frame.Direct
