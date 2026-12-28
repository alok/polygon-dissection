import RegularDissection.OscKernel28

open MeasureTheory Metric
noncomputable section
namespace RegularDissection.Frame.Central
open Direct

theorem division_error {a b z e : ℝ}
    (he : 0 ≤ e) (capacity : a ≠ 0 → 0.9801 ≤ z)
    (err : a ≠ 0 → |z-1| ≤ e) :
    |a / max (1/2) z - b| ≤ (10000/9801) * (|a-b| + e*|b|) := by
  by_cases n : a = 0
  · rw [n,zero_div]
    linarith only [abs_nonneg ((0:ℝ)-b),mul_nonneg he (abs_nonneg b)]
  have k := capacity n
  have pos : 0 < z := by linarith
  rw [max_eq_right (by linarith : 1/2 ≤ z)]
  have eq : z*(a/z-b) = a-b+(-(z-1))*b := by field_simp; ring
  have h := abs_add_le (a-b) (-(z-1)*b)
  rw [← eq,abs_mul,abs_of_pos pos,abs_mul,abs_neg] at h
  linarith only [h,mul_le_mul_of_nonneg_right (err n) (abs_nonneg b),
    mul_le_mul_of_nonneg_right k (abs_nonneg (a/z-b))]

namespace Kernel
variable {G : Diagram} {n : ℕ} {W : Set ℂ} (K : Kernel G n W)
  {f : ℂ → ℝ} {j : ℤ} {M d : ℝ}

theorem mass_error (support : available G W j f) (hd : 0 < d)
    (good : K.w ≤ d) (small : d ≤ G.s/200) (x : ℂ) (hx : f x ≠ 0) :
    |Z K.paths K.μ (jump G j) (body G) x - 1| ≤ 4.02 * (d/G.s) := by
  have hs := G.hs
  have ht : d/G.s ≤ 1/200 := (div_le_iff₀ hs).mpr (by linarith only [small])
  have t : 0 < d/G.s := by positivity
  have v : K.w ≤ (2*(d/G.s))*(G.s/2) := good.trans (le_of_eq (by field_simp))
  obtain ⟨a,b⟩ := K.parts.sandwich (body_compact G) (body_convex G) (half_pos hs)
    (ball_in G) (by positivity) (by linarith only [ht]) v (align G (body_rot G) x j)
  unfold μ
  apply abs_le.mpr
  constructor
  · linarith only [b (support x hx),sq_nonneg (d/G.s),t]
  · linarith only [a,mul_le_mul_of_nonneg_left ht t.le]

theorem point_error (support : available G W j f) (bound : ∀ x, |f x| ≤ M)
    (hd : 0 < d) (good : K.w ≤ d) (small : d ≤ G.s/200)
    {x y : ℂ} (near : ‖x-y‖ < d) :
    |K.rowScale j f x - f y| ≤
      (10000/9801) * (osc d f y + (4.02*(d/G.s))*|f y|) := by
  have hs := G.hs
  have hx : x ∈ ball y d := by rwa [mem_ball,dist_eq_norm]
  have hy : y ∈ ball y d := mem_ball_self hd
  refine (division_error (b:=f y) (by positivity) (K.capacity support x)
    (K.mass_error support hd good small x)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  unfold osc
  exact abs_le.mpr ⟨by linarith only [gap bound hy hx],gap bound hx hy⟩

end Kernel
end RegularDissection.Frame.Central
