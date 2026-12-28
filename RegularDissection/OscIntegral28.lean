import RegularDissection.OscGate28

open Metric Finset MeasureTheory
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {μ : ι → ℝ} {r : ℝ}
  {p : ι → ℂ} {B : Set ℂ} {f F : ℂ → ℝ} {M U : ℝ}

theorem weighted_shift (I : Finset ι) (μ : ι → ℝ) (p : ι → ℂ)
    {T : ℂ → ℝ} (ht : Integrable T) :
    Integrable (fun x => ∑ i ∈ I, μ i * T (x+p i)) ∧
    (∫ x, ∑ i ∈ I, μ i * T (x+p i)) = (∑ i ∈ I, μ i) * ∫ x, T x := by
  have h (i : ι) (_ : i ∈ I) : Integrable (fun x => μ i * T x) := ht.const_mul _
  have a := translated_sum I (fun i => -p i) h
  simp only [sub_neg_eq_add] at a
  refine ⟨a.1,a.2.trans ?_⟩
  simp only [← sum_mul,integral_const_mul]

/-- The boundary of the target is charged only through the source
    selection. The sum of all shifted oscillations is integrable. -/
theorem oscillation (hr : 0 < r) (pos : ∀ i ∈ I, 0 ≤ μ i)
    (bf : ∀ x, |f x| ≤ U) (bF : ∀ x, |F x| ≤ M)
    (eq : ∀ x, Z I μ p B x * F x = f x)
    (hi : Integrable (osc r f)) (hb : Integrable (osc r (chi B))) :
    Integrable (osc r (push I μ p B F)) ∧
    (∫ x, osc r (push I μ p B F) x) ≤
      (∫ x, osc r f x) + 2*M * ((∑ i ∈ I, μ i) * ∫ x, osc r (chi B) x) := by
  obtain ⟨h,b⟩ := weighted_shift I μ p hb
  have a := move_bound hr pos (send_bound p B bF) p (hi.add (h.const_mul (2*M)))
    (row_spread hr pos bf bF eq)
  have e : push I μ p B F =
      fun y => ∑ i ∈ I, μ i * send p B F i (y-p i) := funext fun y => (column I μ p B F y).symm
  rw [e]
  refine ⟨a.1,a.2.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (h.const_mul (2*M)),integral_const_mul,b]

end RegularDissection.Frame.Central
