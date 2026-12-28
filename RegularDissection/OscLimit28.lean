import RegularDissection.OscAverage28

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central.Kernel
open Direct
variable {G : Diagram} {n : ℕ} {W : Set ℂ} (K : Kernel G n W)
  {f : ℂ → ℝ} {j : ℤ} {M d : ℝ}

/-- Uniform approximation to the constant density on the common body.
    Individual means need not vanish, only their final sum. -/
theorem approximation (support : available G W j f) (bound : ∀ x, |f x| ≤ M)
    (hd : 0 < d) (good : K.w ≤ d) (small : d ≤ G.s/200)
    (hf : Integrable f) (hi : Integrable (osc d f)) (y : ℂ) :
    |volume.real (body G) * K.update j f y - chi (body G) y * (∫ x, f x)| ≤
      (10000/9801) * ((∫ x, osc d f x) + 4.02*(d/G.s) * ∫ x, |f x|) := by
  by_cases hy : y ∈ body G
  · have e : volume.real (body G) * K.update j f y =
        ∑ i ∈ K.paths, volume.real (K.E i) * K.rowScale j f (y-jump G j i) := by
      rw [update,push,ite_eq_left hy,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc,μ,mass,mul_div_cancel₀ _ (body_area G).ne']
    rw [e,chi,ite_eq_left hy,one_mul]
    refine (K.compare support bound hd good small hf hi hy).trans ?_
    unfold error
    rw [integral_const_mul,integral_add hi (hf.abs.const_mul _),integral_const_mul]
  rw [update,push,ite_eq_right hy,chi,ite_eq_right hy,zero_mul,mul_zero,sub_zero,abs_zero]
  have hs := G.hs
  have a : 0 ≤ ∫ x, osc d f x := integral_nonneg (osc_nonneg hd bound)
  have b : 0 ≤ ∫ x, |f x| := integral_nonneg (fun _ => abs_nonneg _)
  positivity

end RegularDissection.Frame.Central.Kernel
