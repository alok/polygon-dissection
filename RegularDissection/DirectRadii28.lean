import RegularDissection.DirectFinite28

noncomputable section
namespace RegularDissection.Frame.Direct

def innerR (c : ℝ) := 0.575-0.89*c
def outerR (c : ℝ) := Real.sqrt ((innerR c)^2+c-c^2)
def midR (c : ℝ) := 0.575-c/2

/-- With the radii of the disk and narrow annulus, just two coarse
linear estimates on the square root suffice. -/
theorem band {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/6) :
    0.575-0.2*c ≤ outerR c ∧ outerR c ≤ 0.575-0.02*c := by
  unfold outerR innerR
  have b : 0 ≤ (0.575-0.89*c)^2+c-c^2 := by
    nlinarith [sq_nonneg (0.575-0.89*c),mul_nonneg hc.le (sub_nonneg.mpr cap)]
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith only [hc,mul_nonneg hc.le (sub_nonneg.mpr cap)]
  · rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩

theorem margins {T c s : ℝ} (hc : 0 < c) (cap : c ≤ 1/6) (hs : 0 < s)
    (narrow : s ≤ c/500) (t : |T-0.575| ≤ s) :
    0 < midR c ∧ midR c ≤ 2*T ∧ T ≤ 2*midR c ∧ s ≤ T ∧
    2*s ≤ c-s ∧ outerR c + 4*s ≤ T ∧ T+4*s ≤ 1 ∧
    innerR c + s ≤ midR c-1.6*s ∧ midR c+1.6*s ≤ outerR c-s ∧
    Real.sqrt (3*T^2)+1.6*s ≤ 1-s := by
  obtain ⟨q,r⟩ := band hc cap
  obtain ⟨a,b⟩ := abs_le.mp t
  have lo : 0 ≤ T := by linarith
  have hi : T ≤ 0.576 := by linarith
  have d : Real.sqrt (3*T^2) ≤ 0.998 := by
    rw [Real.sqrt_le_iff]; constructor
    · norm_num
    · nlinarith
  unfold midR innerR
  repeat' apply And.intro
  all_goals linarith

end RegularDissection.Frame.Direct
