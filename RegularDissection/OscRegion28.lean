import RegularDissection.OscPrice28

open Metric MeasureTheory
open scoped Pointwise
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

/-- The actual source can extend beyond the ideal radial intervals
    by s at either end. A further s suffices for every target in B. -/
def firstRegion (c s : ℝ) : Set ℂ :=
  closedBall 0 (c+2*s) ∪ (closedBall 0 (outerR c+2*s) \ ball 0 (innerR c-2*s))

theorem first_measurable (c s : ℝ) : MeasurableSet (firstRegion c s) :=
  measurableSet_closedBall.union (measurableSet_closedBall.diff measurableSet_ball)

theorem in_first {x : ℂ} {c s : ℝ} :
    x ∈ firstRegion c s ↔ ‖x‖ ≤ c+2*s ∨
      ‖x‖ ≤ outerR c+2*s ∧ innerR c-2*s ≤ ‖x‖ := by
  simp only [firstRegion,Set.mem_union,Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,
    not_lt]

theorem first_cover (G : Diagram) {c : ℝ} {j : ℤ} {f : ℂ → ℝ}
    (h : ∀ x, f x ≠ 0 → ‖x‖ ≤ c+G.s ∨
      innerR c-G.s ≤ ‖x‖ ∧ ‖x‖ ≤ outerR c+G.s) :
    Kernel.available G (firstRegion c G.s) j f := by
  intro x hx v hv
  change -G.rot (-j) (-x)+v ∈ body G at hv
  have near : |‖v‖-‖x‖| ≤ G.s := by
    have e := fits G hv
    rw [neg_add_eq_sub] at e
    have b := (abs_norm_sub_norm_le _ _).trans e
    rwa [G.rot_norm,norm_neg] at b
  apply in_first.mpr
  rcases h x hx with a|⟨b,d⟩
  · left; linarith only [(abs_le.mp near).2,a]
  · right
    constructor <;> linarith only [(abs_le.mp near).1,(abs_le.mp near).2,b,d]

theorem first_radius (G : Diagram) {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s) :
    ∀ u ∈ firstRegion c G.s, ‖u‖ ≤ ‖G.z‖ := by
  intro u hu
  rcases in_first.mp hu with a|b
  · linarith only [a,cap,narrow,(abs_le.mp len).1]
  linarith only [b.1,(band hc cap).2,narrow,(abs_le.mp len).1,hc]

end RegularDissection.Frame.Central
