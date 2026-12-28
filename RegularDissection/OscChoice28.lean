import RegularDissection.OscBall28

open Finset
noncomputable section
namespace RegularDissection.Frame.Central

variable {ι : Type*} {D : Set ℂ} {I : Finset ι} {μ : ι → ℝ}

/-- The points witnessing different summands need not agree. -/
theorem independent (nd : D.Nonempty) (pos : ∀ i ∈ I, 0 ≤ μ i)
    {g : ι → ℂ → ℝ} {C : ℝ}
    (bound : ∀ y z : ι → ℂ, (∀ i, y i ∈ D) → (∀ i, z i ∈ D) →
      ∑ i ∈ I, μ i * (g i (y i) - g i (z i)) ≤ C) :
    ∑ i ∈ I, μ i * spread D (g i) ≤ C := by
  classical
  let m := ∑ i ∈ I, μ i
  let S := ∑ i ∈ I, μ i * spread D (g i)
  have hm : 0 ≤ m := sum_nonneg pos
  by_contra! h
  change C < S at h
  let e := (S-C)/(m+1)
  have a : 0 < m+1 := by linarith
  have he : 0 < e := div_pos (sub_pos.mpr h) a
  have eq : e*(m+1) = S-C := div_mul_cancel₀ _ a.ne'
  have get (i : ι) := witness (f:=g i) nd (sub_lt_self (spread D (g i)) he)
  choose y hy z hz approx using get
  have h1 : S - m*e ≤ ∑ i ∈ I, μ i * (g i (y i) - g i (z i)) := by
    unfold S m
    rw [sum_mul,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (approx i).le (pos i hi)
  linarith only [he,eq,h1.trans (bound y z hy hz)]

end RegularDissection.Frame.Central
