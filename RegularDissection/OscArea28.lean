import RegularDissection.OscShell28

open MeasureTheory Metric
open scoped Pointwise Classical
noncomputable section
namespace RegularDissection.Frame.Central

variable {B : Set ℂ} {r t d : ℝ}

/-- A bound independent of the edge count, also valid for curved bodies. -/
theorem tube (compact : IsCompact B) (conv : Convex ℝ B)
    (hb : closedBall 0 r ⊆ B) (ht : 0 < t) (lt : t ≤ 1)
    (hd : 0 < d) (small : d ≤ t*r) :
    Integrable (osc d (chi B)) ∧
      (∫ x, osc d (chi B) x) ≤ 4*t*volume.real B := by
  let S := ((1+t) • B) \ ((1-t) • B)
  have a := compact_scale compact (1+t)
  have b := compact_scale compact (1-t)
  have he : ‖(0:ℂ)‖ ≤ t*r := by rw [norm_zero]; exact hd.le.trans small
  have sub : (1-t) • B ⊆ (1+t) • B := by
    intro x hx
    have hh : x ∈ B := by simpa using inside conv hb ht lt hx he
    simpa using outside conv hb ht hh he
  have hm : MeasurableSet S := a.measurableSet.diff b.measurableSet
  have hv : volume S ≠ ⊤ :=
    (measure_mono (Set.sdiff_subset : S ⊆ (1+t) • B)).trans_lt a.measure_lt_top |>.ne
  obtain ⟨h,e⟩ := chi_integrable hm hv
  have bound := shell conv hb ht lt hd small
  have io : Integrable (osc d (chi B)) := by
    refine h.mono' (osc_measurable hd (chi_bound B)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (osc_nonneg hd (chi_bound B) x)]
    exact bound x
  refine ⟨io,(integral_mono io h bound).trans ?_⟩
  rw [e,show volume.real S = _ from measureReal_sdiff sub b.measurableSet a.measure_lt_top.ne,
    dilated,dilated]
  exact le_of_eq (by ring)

end RegularDissection.Frame.Central
