import RegularDissection.ArcAngle28
import RegularDissection.ArcRound28
open Complex
noncomputable section
namespace RegularDissection.Frame.Direct

def turn (x : ℝ) := exp (x*I)
def dir (h : ℝ) (j : ℤ) := turn (j*h)

theorem unit (x : ℝ) : ‖turn x‖ = 1 := norm_exp_ofReal_mul_I x

theorem add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp only [turn,ofReal_add,add_mul,exp_add]

theorem dist (x y : ℝ) : ‖turn x-turn y‖ ≤ |x-y| := by
  have h : turn x-turn y = (turn (x-y)-1)*turn y := by
    rw [sub_mul,← add,sub_add_cancel,one_mul]
  rw [h,norm_mul,unit,mul_one]
  unfold turn
  rw [mul_comm (↑(x-y):ℂ)]
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

theorem round (z w : ℂ) (hw : ‖w‖ = ‖z‖) {h : ℝ} (hh : 0 < h) :
    ∃ j : ℤ, ‖z*dir h j-w‖ ≤ ‖z‖*(h/2) := by
  let y := (w.arg-z.arg)/h
  let j := Inward.near y
  obtain ⟨l,r⟩ := Inward.fractional y
  have d : y*h = w.arg-z.arg := div_mul_cancel₀ _ hh.ne'
  have q : |(z.arg+j*h)-w.arg| ≤ h/2 := by
    change |(z.arg+(Inward.near y:ℝ)*h)-w.arg| ≤ h/2
    apply abs_le.mpr
    constructor <;> linarith only [d,mul_le_mul_of_nonneg_right l hh.le,
      mul_lt_mul_of_pos_right r hh]
  have sz : (‖z‖:ℂ) * turn z.arg = z := norm_mul_exp_arg_mul_I z
  have sw : (‖z‖:ℂ) * turn w.arg = w := by rw [← hw]; exact norm_mul_exp_arg_mul_I w
  refine ⟨j,?_⟩
  have e : z*dir h j-w = (‖z‖:ℂ)*(turn (z.arg+j*h)-turn w.arg) := by
    rw [mul_sub,sw,add,← mul_assoc,sz]
    rfl
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
  exact mul_le_mul_of_nonneg_left ((dist _ _).trans q) (norm_nonneg _)

theorem translate (h : ℝ) (i : ℤ) (p : ℕ) (j : ℤ) :
    dir h (i+p*j) = dir h i*dir (p*h) j := by
  unfold dir
  rw [← add]
  congr 1
  push_cast
  ring

end RegularDissection.Frame.Direct
