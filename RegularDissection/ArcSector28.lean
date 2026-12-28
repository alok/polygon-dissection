import RegularDissection.ThinArc28
open Real
noncomputable section
namespace RegularDissection.Frame.Inward

def tilt (α x y : ℝ) : ℝ × ℝ :=
  (x*cos α-y*sin α,x*sin α+y*cos α)

def sector (R r θ α : ℝ) := tilt α (r*cos θ-R) (r*sin θ)

/-- A sector is measured by true arc length at R. The estimates are homogeneous. -/
structure OnSector (D : ℝ) (p : ℝ × ℝ) : Prop where
  data : ∃ R r θ α, 1000*D ≤ R ∧ |r-R| ≤ 1.0009*D ∧ R*|θ| ≤ 0.159*D ∧
    |α| ≤ 0.0001 ∧ sector R r θ α = p

theorem tilt_bounds {x y α A B e : ℝ}
    (hx : |x| ≤ A) (hy : |y| ≤ B) (ha : |α| ≤ e) :
    |(tilt α x y).1| ≤ A+B*e ∧ |(tilt α x y).2| ≤ A*e+B := by
  have h : |sin α| ≤ e := Real.abs_sin_le_abs.trans ha
  have c := Real.abs_cos_le_one α
  have p {w C : ℝ} (hw : |w| ≤ C) : |w*cos α| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) c).trans hw
  have q {w C : ℝ} (hw : |w| ≤ C) : |w*sin α| ≤ C*e := by
    rw [abs_mul]
    exact mul_le_mul hw h (abs_nonneg _) ((abs_nonneg _).trans hw)
  exact ⟨(abs_sub _ _).trans (add_le_add (p hx) (q hy)),
    (abs_add_le _ _).trans (add_le_add (q hx) (p hy))⟩

theorem sector_box {D : ℝ} {p : ℝ × ℝ} (hd : 0 < D) (hp : OnSector D p) :
    |p.1| ≤ 1.001*D ∧ |p.2| ≤ 0.160*D := by
  obtain ⟨R,r,θ,α,hR,hr,hθ,ha,rfl⟩ := hp.data
  have hR' : 0 < R := by linarith
  have t : |θ| ≤ 0.00016 :=
    (mul_le_mul_iff_right₀ hR').mp (by linarith)
  have rpos : 0 < r := by linarith [(abs_le.mp hr).1]
  have rt : r*|θ| ≤ 0.1592*D := by
    have a := mul_le_mul (abs_le.mp hr).2 t (abs_nonneg _) (by positivity)
    linarith
  have h : |r*sin θ| ≤ 0.1592*D := by
    rw [abs_mul,abs_of_pos rpos]
    exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs rpos.le).trans rt
  have b := mul_le_mul rt t (abs_nonneg _) (by positivity)
  rw [mul_assoc,← sq, sq_abs] at b
  have c : |r*cos θ-R| ≤ 1.00092*D := by
    have low := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=θ)) rpos.le
    have hi := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) rpos.le
    obtain ⟨l,u⟩ := abs_le.mp hr
    apply abs_le.mpr
    constructor <;> linarith
  obtain ⟨l,u⟩ := tilt_bounds c h ha
  unfold sector
  constructor <;> linarith only [l,u,hd]

end RegularDissection.Frame.Inward
