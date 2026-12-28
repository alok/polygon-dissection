import RegularDissection.StrictOperations28

open Metric MeasureTheory
noncomputable section
namespace RegularDissection.Frame.Central

/-- Keep the continuity points of all finite sums at once. -/
theorem AlmostContinuous.uniform {f : ℂ → ℝ} {g : ℕ → ℂ → ℝ}
    (hg : ∀ n, AlmostContinuous (g n))
    (approx : ∀ δ : ℝ, 0 < δ → ∃ n, ∀ x, |f x - g n x| < δ) :
    AlmostContinuous f := by
  have h : ∀ᵐ x : ℂ, ∀ n, ContinuousAt (g n) x := ae_all_iff.mpr hg
  unfold AlmostContinuous
  filter_upwards [h] with x hx
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨n,hn⟩ := approx (ε/3) (by positivity)
  obtain ⟨d,hd,p⟩ := Metric.continuousAt_iff.mp (hx n) (ε/3) (by positivity)
  refine ⟨d,hd,?_⟩
  intro y hy
  have between := p hy
  have a := abs_lt.mp (hn y)
  have b := abs_lt.mp (hn x)
  rw [Real.dist_eq,abs_lt] at between ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2,between.1,between.2]

end RegularDissection.Frame.Central
