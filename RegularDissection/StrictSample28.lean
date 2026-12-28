import RegularDissection.StrictDarboux28

open MeasureTheory Metric Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {p : ι → ℂ} {w M : ℝ}
  {W : Set ℂ} {E : ι → Set ℂ} {f : ℂ → ℝ}

/-- The same cell masses work at every translation. The error uses only
    the oscillation on the translated cell, not the whole plane. -/
theorem Cells.sample (h : Cells I p w W E) (hw : 0<w) (meas : MeasurableSet W)
    (bound : ∀ x, |f x| ≤ M) (hf : Integrable f) (ho : Integrable (osc w f)) (x : ℂ) :
    |(∑ i ∈ I, volume.real (E i)*f (x+p i)) - ∫ y in W, f (x+y)| ≤
      ∫ y in W, osc w f (x+y) := by
  rw [← integral_indicator meas,← integral_indicator meas]
  have a := measurePreserving_add_left volume x
  apply h.quadrature ((a.integrable_comp_of_integrable hf).indicator meas)
    ((a.integrable_comp_of_integrable ho).indicator meas)
  · intro u
    by_cases t : u ∈ W
    · rw [Set.indicator_of_mem t]
      exact osc_nonneg hw bound _
    · rw [Set.indicator_of_notMem t]
  · intro u hu
    by_contra t
    exact hu (Set.indicator_of_notMem t _)
  intro i hi u hu
  have m : u ∈ W := h.partition ▸ Set.mem_iUnion₂.mpr ⟨i,hi,hu⟩
  rw [Set.indicator_of_mem m,Set.indicator_of_mem m]
  have near : x+p i ∈ ball (x+u) w := by
    rw [mem_ball,dist_eq_norm,add_sub_add_left_eq_sub]
    exact h.near i hi u hu
  have r := mem_ball_self (x:=x+u) hw
  exact abs_le.mpr ⟨by rw [neg_le,neg_sub];exact gap bound r near,gap bound near r⟩

end RegularDissection.Frame.Central
