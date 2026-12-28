import RegularDissection.CentralIntegral28

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {μ : ι → ℝ} {p : ι → ℂ} {B : Set ℂ}
    {f : ℂ → ℝ}

theorem conserve (hB : MeasurableSet B) (hf : Integrable f)
    (mass : ∀ x, f x ≠ 0 → 1/2 ≤ Z I μ p B x) :
    let g := push I μ p B (scale I μ p B f)
    Integrable g ∧ (∫ y, g y) = ∫ x, f x := by
  intro g
  obtain ⟨a,b⟩ := adjoint I μ p hB (regular I μ p hB hf)
  refine ⟨a,b.trans ?_⟩
  exact integral_congr_ae (Filter.Eventually.of_forall (remove I μ p B mass))

/-- Exact L¹ contraction, even if different choices have large overlap. -/
theorem contraction (hB : MeasurableSet B) (hf : Integrable f)
    (mass : ∀ x, f x ≠ 0 → 1/2 ≤ Z I μ p B x)
    (pos : ∀ i ∈ I, 0 ≤ μ i) :
    (∫ y, |push I μ p B (scale I μ p B f) y|) ≤ ∫ x, |f x| := by
  have aa : Integrable (fun x => |f x|) := hf.abs
  have m : ∀ x, |f x| ≠ 0 → 1/2 ≤ Z I μ p B x :=
    fun x hx => mass x (fun h => hx (by rw [h,abs_zero]))
  obtain ⟨g,b⟩ := conserve hB aa m
  rw [← b]
  apply integral_mono (conserve hB hf mass).1.abs g
  intro y
  change |push I μ p B (scale I μ p B f) y| ≤ push I μ p B (scale I μ p B (fun x => |f x|)) y
  unfold push
  split
  · refine (abs_sum_le_sum_abs (fun i => μ i * scale I μ p B f (y-p i)) I).trans (sum_le_sum ?_)
    intro i hi
    have t : 0 < max (1/2) (Z I μ p B (y-p i)) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [abs_mul,abs_of_nonneg (pos i hi),scale,scale,abs_div,abs_of_pos t]
  · exact le_of_eq abs_zero

end RegularDissection.Frame.Central
