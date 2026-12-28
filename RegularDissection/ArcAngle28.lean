import RegularDissection.ArcSector28
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Real
noncomputable section
namespace RegularDissection.Frame.Inward

def polar (R α : ℝ) (p : ℝ × ℝ) : ℂ :=
  let q := tilt (-α) p.1 p.2
  ⟨R+q.1,q.2⟩

/-- Actual signed arc length, not the polar angle. The input is rotated
back from the grid to the radial coordinates at its centre. -/
def lengthAt (R α : ℝ) (p : ℝ × ℝ) := R * (polar R α p).arg

theorem arg_bound (z : ℂ) (h : 0 < z.re) : |z.arg| ≤ |z.im| / z.re := by
  have h₁ := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h)
  have h₂ := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h)
  have b := Real.abs_arctan_le_abs (x:=Real.tan z.arg)
  rw [Real.arctan_tan h₁ h₂,Complex.tan_arg,abs_div,abs_of_pos h] at b
  exact b

theorem arc_bound {D R α : ℝ} {p : ℝ × ℝ}
    (hd : 0 < D) (hr : 1000*D ≤ R) (ha : |α| ≤ 0.0001)
    (hx : |p.1| ≤ 1.001*D) (hy : |p.2| ≤ 1.001*D) :
    |lengthAt R α p| ≤ 1.002*|p.2|+0.0002*D := by
  have hr' : 0 < R := by linarith
  have h := tilt_bounds hx (le_refl |p.2|) (show |-α| ≤ 0.0001 by rwa [abs_neg])
  let z := polar R α p
  have hz : R ≤ 1.002*z.re := by
    change R ≤ 1.002*(R+(tilt (-α) p.1 p.2).1)
    linarith only [hr,hy,(abs_le.mp h.1).1,hd]
  have h₀ : 0 < z.re := by linarith
  have h₁ : |z.im| ≤ 1.001*D*0.0001+|p.2| := h.2
  have k := (le_div_iff₀ h₀).mp (arg_bound z h₀)
  unfold lengthAt
  rw [abs_mul, abs_of_pos hr']
  change R*|z.arg| ≤ _
  linarith only [k,h₁,hd,mul_le_mul_of_nonneg_right hz (abs_nonneg z.arg)]

end RegularDissection.Frame.Inward
