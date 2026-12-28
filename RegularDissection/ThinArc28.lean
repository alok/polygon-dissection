import RegularDissection.ThinFinal28
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

open Real Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28

theorem arc_from_height {D r θ y : ℝ} (hd : 0 < D) (hu : D ≤ 0.1)
    (hr : 0.9 ≤ r) (hw : |θ| ≤ 1.011*D)
    (hy : |r*Real.sin θ-y| ≤ 0.005*D) :
    |θ| ≤ 1.9*|y| + 0.010*D := by
  have hh : |θ| ≤ π/2 := by linarith only [hw,hu,Real.pi_gt_three]
  have h : 0.6 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_d2])
  have hs := (mul_le_mul_of_nonneg_right h (abs_nonneg θ)).trans
    (Real.mul_abs_le_abs_sin hh)
  have ha : |r*Real.sin θ| ≤ |r*Real.sin θ-y| + |y| := by
    simpa using abs_add_le (r*Real.sin θ-y) y
  rw [abs_mul,abs_of_pos (show 0 < r by linarith)] at ha
  linarith only [hs,ha,hy,hd,abs_nonneg y,mul_le_mul_of_nonneg_right hr (abs_nonneg (Real.sin θ))]

end RegularDissection.Frame.Phase28
