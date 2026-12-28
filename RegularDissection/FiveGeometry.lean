import RegularDissection.CrossRegion
import RegularDissection.GlideAnnulus

/-! A three-triangle fan for the four pentagonal motifs. -/
noncomputable section
open scoped ComplexConjugate
namespace RegularDissection.Glide
namespace Five
variable {r : ℂ} {s : ℕ}

def A (r : ℂ) (u : ℝ) := 1+u*(conj r-1)
def B (r : ℂ) (u : ℝ) := u*(1-r)
def C (r : ℂ) (u : ℝ) := u*(1-r^2)
def D (r : ℂ) (u : ℝ) := r+2*u*(1-r)

theorem first (r : ℂ) (u : ℝ) :
    side (C r u) (B r u) (A r u) =
      u*r.im*(1-2*r.re)*(1-2*u*(1-r.re)) := by
  simp only [side,area,A,B,C,pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem second (hr : r.re^2+r.im^2 = 1) (u : ℝ) :
    side (C r u) (A r u) 1 =
      u*r.im*(1-2*u*(1+r.re-2*r.re^2)) := by
  simp only [side,area,C,A,pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination -u^2*r.im*hr

theorem third (hr : r.re^2+r.im^2 = 1) (u : ℝ) :
    side (C r u) 1 (D r u) = r.im*(1-2*u)*(1-2*u*(1-r.re)) := by
  simp only [side,area,C,D,pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  linear_combination -u*r.im*(1-2*u)*hr

theorem factors (hs : 1 ≤ s) (hs' : s ≤ 4) {x : ℝ} (hx : 1/4 < x) :
    0 < amount s ∧ 0 < 1-2*amount s ∧ 0 < 1-2*amount s*(1-x) ∧
      0 < 1-2*amount s*(1+x-2*x^2) := by
  have hu : 0 < amount s := by unfold amount; positivity
  have hp : 0 < 1-2*amount s := by unfold amount; field_simp; linarith
  have h₀ : 0 < x := by linarith
  have h₁ : x-2*x^2 < 1/8 := by
    nlinarith [sq_pos_of_pos (show 0 < x-1/4 by linarith)]
  have h₂ : (s:ℝ) ≤ 4 := by exact_mod_cast hs'
  refine ⟨hu,hp,by nlinarith [mul_pos hu h₀],?_⟩
  have h₃ := mul_lt_mul_of_pos_left h₁ (by positivity : 0 < (s:ℝ))
  unfold amount
  field_simp
  nlinarith

end Five
end RegularDissection.Glide
