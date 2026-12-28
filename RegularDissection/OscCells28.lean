import RegularDissection.OscBall28

open Finset MeasureTheory Metric
noncomputable section
namespace RegularDissection.Frame.Central

variable {ι : Type*} {I : Finset ι} {p : ι → ℂ} {w : ℝ}
  {W : Set ℂ} {E : ι → Set ℂ}

theorem Cells.finite (h : Cells I p w W E) (i : ι) (hi : i ∈ I) : volume (E i) ≠ ⊤ := by
  have s : E i ⊆ closedBall (p i) w := by
    intro u hu
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact (h.near _ hi _ hu).le
  exact ((measure_mono s).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

/-- Compare the exact weighted sum against an integral. The support test
    is one-sided. The error majorant may extend outside the table. -/
theorem Cells.quadrature (h : Cells I p w W E) {f H : ℂ → ℝ} {v : ι → ℝ}
    (hf : Integrable f) (hH : Integrable H) (nn : ∀ u, 0 ≤ H u)
    (cover : ∀ u, f u ≠ 0 → u ∈ W)
    (delta : ∀ i ∈ I, ∀ u ∈ E i, |v i - f u| ≤ H u) :
    |(∑ i ∈ I, volume.real (E i) * v i) - ∫ u, f u| ≤ ∫ u, H u := by
  have s : (∫ u in W, f u) = ∫ u, f u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      by_contra b
      exact hu (cover u b)
  rw [← s]
  refine le_trans ?_ (setIntegral_le_integral (s:=W) hH (Filter.Eventually.of_forall nn))
  rw [← h.partition,integral_biUnion_finset I h.measurable h.separate (fun _ _ => hf.integrableOn),
    integral_biUnion_finset I h.measurable h.separate (fun _ _ => hH.integrableOn),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hv : IntegrableOn (fun _ => v i) (E i) := integrableOn_const (h.finite i hi)
  rw [← smul_eq_mul,← setIntegral_const,← integral_sub hv hf.integrableOn]
  refine abs_integral_le_integral_abs.trans ?_
  exact setIntegral_mono_on (hv.sub hf.integrableOn).abs hH.integrableOn
    (h.measurable i hi) (delta i hi)

end RegularDissection.Frame.Central
