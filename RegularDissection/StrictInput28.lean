import RegularDissection.StrictRegular28

open MeasureTheory Metric Filter
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

def AlmostContinuous (f : ℂ → ℝ) := ∀ᵐ x : ℂ, ContinuousAt f x

theorem AlmostContinuous.meas {f : ℂ → ℝ} (h : AlmostContinuous f) :
    AEMeasurable f volume := by
  let S := {x | ContinuousAt f x}
  have c : ContinuousOn f S := fun x hx => ContinuousAt.continuousWithinAt hx
  refine ⟨S.piecewise f (fun _ => 0),
    c.measurable_piecewise continuousOn_const (measurableSet_of_continuousAt f),?_⟩
  unfold AlmostContinuous at h
  filter_upwards [h] with x hx
  simp only [Set.piecewise,ite_eq_left (show x ∈ S from hx)]

theorem AlmostContinuous.integrable {f : ℂ → ℝ} (h : AlmostContinuous f)
    {M T : ℝ} (bound : ∀ x, |f x| ≤ M) (support : ∀ x, f x ≠ 0 → ‖x‖ ≤ T) :
    Integrable f := by
  obtain ⟨a,_⟩ := chi_integrable (B:=closedBall (0:ℂ) T)
    measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top.ne
  refine (a.const_mul M).mono' h.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,chi]
  by_cases b : x ∈ closedBall (0:ℂ) T
  · rw [ite_eq_left b,mul_one]; exact bound x
  have v : f x = 0 := by
    by_contra p
    exact b (by rw [mem_closedBall,dist_zero_right];exact support x p)
  rw [v,abs_zero,ite_eq_right b,mul_zero]

/-- The same bound already used for the transport supplies the
    regularity required for averaging and the missing integrability. -/
theorem fifth.regular {G : Diagram} {f : ℂ → ℝ} {T d U M : ℝ}
    (oscill : fifth d U f) (hd : 0 < d) (hu : 0 ≤ U)
    (hg : 0 < G.step) (hs : G.step ≤ 0.35^5)
    (bound : ∀ x, |f x| ≤ M) (support : ∀ x, f x ≠ 0 → ‖x‖ ≤ T) :
    AlmostContinuous f ∧ Integrable f := by
  suffices a : AlmostContinuous f from ⟨a,a.integrable bound support⟩
  refine ae_of_osc bound support (fun n => d*G.step^n) (fun n => by positivity) ?_
  intro δ hδ
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 0.35) (by norm_num)).const_mul U
  rw [mul_zero] at h0
  obtain ⟨n,hn⟩ := (h0.eventually (gt_mem_nhds hδ)).exists
  exact ⟨n,(decay_fifth hd hu hg hs oscill n).trans_lt hn⟩

end RegularDissection.Frame.Central
