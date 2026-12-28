import RegularDissection.OscBall28

open MeasureTheory Metric Finset
noncomputable section
namespace RegularDissection.Frame.Central

variable {ι : Type*} {I : Finset ι} {μ : ι → ℝ} {r : ℝ}

theorem osc_nonneg {f : ℂ → ℝ} {M : ℝ} (hr : 0 < r) (hf : ∀ x, |f x| ≤ M)
    (x : ℂ) : 0 ≤ osc r f x := spread_nonneg (nonempty_ball.mpr hr) hf

theorem shift_osc (r : ℝ) (f : ℂ → ℝ) (a x : ℂ) :
    osc r (fun t => f (t+a)) x = osc r f (x+a) := by
  unfold osc spread
  congr 1
  ext t
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y+a,by simpa only [mem_ball,dist_add_right] using hy,
      z+a,by simpa only [mem_ball,dist_add_right] using hz,rfl⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    refine ⟨y-a,?_,z-a,?_,by simp⟩
    · rw [mem_ball,← dist_add_right _ _ a,sub_add_cancel]
      exact hy
    · rw [mem_ball,← dist_add_right _ _ a,sub_add_cancel]
      exact hz

theorem gather (hr : 0 < r) (pos : ∀ i ∈ I, 0 ≤ μ i)
    {g : ι → ℂ → ℝ} {U : ℝ} (bg : ∀ i x, |g i x| ≤ U)
    (p : ι → ℂ) (x : ℂ) :
    osc r (fun t => ∑ i ∈ I, μ i * g i (t-p i)) x ≤
      ∑ i ∈ I, μ i * osc r (g i) (x-p i) := by
  apply spread_le (nonempty_ball.mpr hr)
  intro y hy z hz
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (pos i hi)
  apply gap (bg i)
  · simpa only [mem_ball,dist_sub_right] using hy
  · simpa only [mem_ball,dist_sub_right] using hz

end RegularDissection.Frame.Central
