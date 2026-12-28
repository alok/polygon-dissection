import RegularDissection.OscRegion28

open Metric MeasureTheory
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

theorem first_width {c s : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (hs : 0 < s) (narrow : s ≤ c/500) :
    (c+2*s)^2 + ((outerR c+2*s)^2-(innerR c-2*s)^2) ≤ 1.01*c := by
  have lo : 0 ≤ (innerR c)^2+c-c^2 := by
    nlinarith only [sq_nonneg (innerR c),hc, mul_nonneg hc.le (sub_nonneg.mpr cap)]
  have e : outerR c ^ 2 = (innerR c)^2+c-c^2 := Real.sq_sqrt lo
  have k : c+s+outerR c+innerR c ≤ 5/4 := by
    unfold innerR
    linarith only [cap,narrow,(band hc cap).2]
  linarith only [e,mul_le_mul_of_nonneg_right k hs.le,narrow]

theorem first_area {c s : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (hs : 0 < s) (narrow : s ≤ c/500) :
    volume.real (firstRegion c s) ≤ 1.01*c*area 1 := by
  have a : 0 ≤ innerR c-2*s := by unfold innerR; linarith
  have b : innerR c-2*s ≤ outerR c+2*s := by
    unfold innerR
    linarith only [(band hc cap).1,hc,hs]
  have k : ball (0:ℂ) (innerR c-2*s) ⊆ closedBall 0 (outerR c+2*s) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall b)
  have h : volume.real (ball (0:ℂ) (innerR c-2*s)) =
      (innerR c-2*s)^2 * volume.real (ball (0:ℂ) 1) := by
    rw [← disk_area (0:ℂ) a,measureReal_def,measureReal_def,Complex.volume_ball,
      Complex.volume_closedBall]
  unfold firstRegion
  refine (measureReal_union_le _ _).trans ?_
  rw [measureReal_sdiff k measurableSet_ball (isCompact_closedBall _ _).measure_lt_top.ne,h,
    disk_area _ (by positivity),disk_area _ (a.trans b),area,disk_area _ (by norm_num)]
  rw [one_pow,one_mul,← sub_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (first_width hc cap hs narrow) measureReal_nonneg

end RegularDissection.Frame.Central
