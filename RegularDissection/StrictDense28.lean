import RegularDissection.StrictPeriod28

open MeasureTheory Metric Finset Filter
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι α : Type*} {p : ι → ℂ} {W : Set ℂ} {L : AddSubgroup ℂ}

theorem dense_cells (dense : DenseRange p) (compact : IsCompact (closure W))
    (meas : MeasurableSet W) {w : ℝ} (hw : 0<w) :
    ∃ I : Finset ι, ∃ E, Cells I p w W E := by
  have cov : closure W ⊆ ⋃ i, ball (p i) w := by
    intro u _
    obtain ⟨i,h⟩ := dense.exists_dist_lt u hw
    exact Set.mem_iUnion.mpr ⟨i,h⟩
  obtain ⟨I,g⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_ball) cov
  refine ⟨I,divide meas ?_⟩
  intro u hu
  obtain ⟨i,hi,r⟩ := Set.mem_iUnion₂.mp (g (subset_closure hu))
  refine ⟨i,hi,?_⟩
  rwa [norm_sub_rev,← dist_eq_norm]

theorem period_add (L : AddSubgroup ℂ) (f : ℂ → ℝ) (x : ℂ) (l : L) :
    periodSum L f (x+(l:ℂ)) = periodSum L f x := by
  unfold periodSum
  simp only [add_assoc]
  exact (Equiv.addLeft l).tsum_eq (fun k : L => f (x+(k:ℂ)))

/-- A single finite set of legal words works simultaneously for every
    prescribed test function and every translation. -/
theorem dense_mean [Finite α] [DiscreteTopology L] [Countable L]
    (dense : DenseRange p) (dom : IsAddFundamentalDomain L W volume)
    (compact : IsCompact (closure W)) (meas : MeasurableSet W)
    {f : α → ℂ → ℝ} {M T : ℝ} (reg : ∀ a, AlmostContinuous (f a))
    (bound : ∀ a x, |f a x| ≤ M) (supp : ∀ a x, f a x ≠ 0 → ‖x‖ ≤ T)
    {δ : ℝ} (hd : 0<δ) :
    ∃ I : Finset ι, ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i ∈ I, μ i) = 1 ∧
    ∀ a x, |(∑ i ∈ I, μ i * periodSum L (f a) (x+p i)) -
      (∫ y, f a y)/volume.real W| < δ := by
  have v : 0 < volume.real W := ENNReal.toReal_pos (dom.measure_ne_zero (NeZero.ne _))
    ((measure_mono subset_closure).trans_lt compact.measure_lt_top).ne
  have all : ∀ᶠ n : ℕ in atTop, ∀ a, (∫ y, osc ((1/2:ℝ)^n) (f a) y) < δ*volume.real W :=
    eventually_all.mpr fun a => ((reg a).osc_limit (bound a) (supp a)).eventually
      (gt_mem_nhds (mul_pos hd v))
  obtain ⟨n,hn⟩ := all.exists
  have w : 0 < (1/2:ℝ)^n := by positivity
  obtain ⟨I,E,h⟩ := dense_cells dense compact meas w
  refine ⟨I,fun i => volume.real (E i)/volume.real W,
    fun _ => div_nonneg measureReal_nonneg v.le,?_,?_⟩
  · rw [← sum_div,← h.area_sum (Subset.refl _),h.partition,div_self v.ne']
  intro a x
  simp only [div_mul_eq_mul_div,← sum_div,← sub_div,abs_div,abs_of_pos v]
  apply (div_lt_iff₀ v).mpr
  exact (h.periodic_error w dom meas (bound a) (supp a)
    ((reg a).integrable (bound a) (supp a)) x).trans_lt (hn a)

end RegularDissection.Frame.Central
