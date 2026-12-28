import RegularDissection.OscSupport28

open MeasureTheory
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} (R : Schedule G) {M c U e : ℝ}

def base (M : ℝ) := M * volume.real (R.region 0)

theorem explicit (hm : 0 ≤ M) (hu : 0 ≤ U) (small : e ≤ 0.00007)
    (first : R.region 0 = firstRegion c G.s)
    (hc : 0 < c) (cap : c ≤ 1/6) (narrow : G.s ≤ c/500) :
    R.amount M (R.budget M U (R.base M) e) ≤
      (2:ℝ)^R.start / volume.real (body G) * (4.3*M*c*area 1 + 113*U) := by
  have hA := body_area G
  have r := mul_nonneg hm (show 0 ≤ volume.real (R.region 0) from measureReal_nonneg)
  have v : M*volume.real (R.region 0) ≤ M*(1.01*c*area 1) := by
    rw [first]
    exact mul_le_mul_of_nonneg_left (first_area hc cap G.hs narrow) hm
  have b : (40000/9801)*(M*volume.real (R.region 0)+
        (80/3)*R.budget M U (R.base M) e) ≤ 4.3*M*c*area 1+113*U := by
    unfold budget base
    linarith only [v,hu,r,mul_le_mul_of_nonneg_right small r,
      mul_nonneg hm (mul_nonneg hc.le (area_pos (show (0:ℝ)<1 by norm_num)).le)]
  unfold amount
  rw [mul_div_assoc,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left b (by positivity)

end RegularDissection.Frame.Central.Schedule
