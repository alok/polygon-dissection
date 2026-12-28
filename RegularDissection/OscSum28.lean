import RegularDissection.OscTranslate28

open MeasureTheory Metric Finset
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {μ : ι → ℝ} {r : ℝ}

theorem translated_sum (I : Finset ι) (p : ι → ℂ)
    {t : ι → ℂ → ℝ} (ht : ∀ i ∈ I, Integrable (t i)) :
    Integrable (fun x => ∑ i ∈ I, t i (x-p i)) ∧
    (∫ x, ∑ i ∈ I, t i (x-p i)) = ∫ x, ∑ i ∈ I, t i x := by
  have hs (i) (hi : i ∈ I) : Integrable (fun x => t i (x-p i)) :=
    translate _ (ht i hi)
  refine ⟨integrable_finsetSum _ hs,?_⟩
  rw [integral_finsetSum _ hs,integral_finsetSum _ ht]
  apply sum_congr rfl
  intro i _
  simp only [sub_eq_neg_add]
  exact integral_add_left_eq_self (t i) (-p i)

theorem collect (pos : ∀ i ∈ I, 0 ≤ μ i) {g : ι → ℂ → ℝ}
    {U : ℝ} (bg : ∀ i x, |g i x| ≤ U) (p : ι → ℂ)
    (x : ℂ) : |∑ i ∈ I, μ i * g i (x-p i)| ≤ ∑ i ∈ I, μ i * U := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul,abs_of_nonneg (pos i hi)]
  exact mul_le_mul_of_nonneg_left (bg _ _) (pos i hi)

/-- One integrable bound for the total at the source suffices, even
    when distinct paths are translated by different amounts. -/
theorem move_bound (hr : 0 < r) (pos : ∀ i ∈ I, 0 ≤ μ i)
    {g : ι → ℂ → ℝ} {U : ℝ} (bg : ∀ i x, |g i x| ≤ U)
    (p : ι → ℂ) {H : ℂ → ℝ} (hi : Integrable H)
    (source : ∀ x, ∑ i ∈ I, μ i * osc r (g i) x ≤ H x) :
    let out := fun y => ∑ i ∈ I, μ i * g i (y-p i)
    Integrable (osc r out) ∧ (∫ y, osc r out y) ≤ ∫ x, H x := by
  intro out
  let t := fun i x => μ i * osc r (g i) x
  have ih (i) (a : i ∈ I) : Integrable (t i) := by
    refine hi.mono' (measurable_const.mul (osc_measurable hr (bg i))).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have nn (j) (b : j ∈ I) : 0 ≤ t j x :=
      mul_nonneg (pos _ b) (osc_nonneg hr (bg j) x)
    rw [Real.norm_eq_abs,abs_of_nonneg (nn i a)]
    exact (single_le_sum nn a).trans (source x)
  obtain ⟨a,b⟩ := translated_sum I p ih
  have c := gather hr pos bg p
  have io : Integrable (osc r out) := by
    refine a.mono' (osc_measurable hr (collect pos bg p)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (osc_nonneg hr (collect pos bg p) x)]
    exact c x
  refine ⟨io,(integral_mono io a c).trans ?_⟩
  rw [b]
  exact integral_mono (integrable_finsetSum _ ih) hi source

end RegularDissection.Frame.Central
