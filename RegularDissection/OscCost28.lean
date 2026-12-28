import RegularDissection.OscRun28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} (R : Schedule G)

def ceiling (G : Diagram) (M C : ℝ) : ℕ → ℝ
  | 0 => M
  | i+1 => C * 0.35^i / volume.real (body G)

theorem ceiling_nonneg {M C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C) (i : ℕ) :
    0 ≤ ceiling G M C i := by
  cases i with
  | zero => exact hm
  | succ i => exact div_nonneg (by positivity) (body_area G).le

theorem ceiling_sum (M C : ℝ) (i : ℕ) :
    ∑ l ∈ range (i+1), ceiling G M C l * volume.real (R.region l) =
      M * volume.real (R.region 0) + (80/13)*C*(1-0.35^i) := by
  induction i with
  | zero => simp [ceiling]
  | succ i ih =>
    rw [sum_range_succ,ih,ceiling,region_area,pow_succ]
    have h := (body_area G).ne'
    field_simp
    ring

theorem short_sum {M C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C) (i : ℕ) :
    ∑ l ∈ range i, ceiling G M C l * volume.real (R.region l) ≤
      M * volume.real (R.region 0) + 7*C := by
  cases i with
  | zero =>
    rw [range_zero,sum_empty]
    have h : 0 ≤ volume.real (R.region 0) := measureReal_nonneg
    positivity
  | succ i =>
    rw [ceiling_sum]
    linarith only [hc,mul_nonneg hc (pow_nonneg (by norm_num : (0:ℝ) ≤ 0.35) i)]

theorem weighted (M C : ℝ) (i : ℕ) :
    ∑ l ∈ range (i+1), (2:ℝ)^l * ceiling G M C l * volume.real (R.region l) =
      M * volume.real (R.region 0) + (80/3)*C*(1-0.7^i) := by
  induction i with
  | zero => simp [ceiling]
  | succ i ih =>
    have e : (2:ℝ)^i * 0.35^i = 0.7^i := by rw [← mul_pow]; norm_num
    rw [sum_range_succ,ih,ceiling,region_area,pow_succ,pow_succ]
    have h := (body_area G).ne'
    rw [← e]
    field_simp
    ring

end RegularDissection.Frame.Central.Schedule
