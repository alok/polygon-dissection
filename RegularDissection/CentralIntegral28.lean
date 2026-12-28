import RegularDissection.CentralCells28
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
variable {ι : Type*} {I : Finset ι} {μ : ι → ℝ} {p : ι → ℂ} {B : Set ℂ}
    {f F : ℂ → ℝ}

theorem regular (I : Finset ι) (μ : ι → ℝ) (p : ι → ℂ)
    (hB : MeasurableSet B) (hf : Integrable f) : Integrable (scale I μ p B f) := by
  have hz : Measurable (Z I μ p B) := by
    refine Finset.measurable_fun_sum I (fun i _ => ?_)
    exact Measurable.ite (hB.preimage (measurable_id.add measurable_const))
      measurable_const measurable_const
  refine (hf.norm.const_mul 2).mono' (hf.aemeasurable.div
    (measurable_const.max hz).aemeasurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using norm_scale I μ p B f x

theorem translate {g : ℂ → ℝ} (a : ℂ) (hg : Integrable g) :
    Integrable (fun y => g (y-a)) := by
  have t := measurePreserving_add_left volume (-a)
  have b : Integrable (fun y => g (-a+y)) := t.integrable_comp_of_integrable hg
  simpa only [sub_eq_neg_add] using b

/-- Duality of two finite sums, valid even for signed cell masses. -/
theorem adjoint (I : Finset ι) (μ : ι → ℝ) (p : ι → ℂ)
    (hB : MeasurableSet B) (hF : Integrable F) :
    Integrable (push I μ p B F) ∧
    (∫ y, push I μ p B F y) = ∫ x, Z I μ p B x * F x := by
  let g := fun i x => μ i * send p B F i x
  have hg (i) : Integrable (g i) := (hF.indicator
    (hB.preimage (measurable_id.add (measurable_const (a:=p i))))).const_mul _
  let k := fun i y => g i (y-p i)
  have hk (i) : Integrable (k i) := translate _ (hg i)
  have t : push I μ p B F = fun y => ∑ i ∈ I, k i y :=
    funext fun y => (column I μ p B F y).symm
  have r : (fun x => Z I μ p B x * F x) = fun x => ∑ i ∈ I, g i x :=
    funext fun x => (row I μ p B F x).symm
  rw [t,r,integral_finsetSum _ (fun i _ => hk i),integral_finsetSum _ (fun i _ => hg i)]
  refine ⟨integrable_finsetSum _ (fun i _ => hk i),sum_congr rfl ?_⟩
  intro i _
  simp only [k,sub_eq_neg_add]
  exact integral_add_left_eq_self (g i) (-p i)

end RegularDissection.Frame.Central
