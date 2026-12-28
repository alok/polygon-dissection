import RegularDissection.OscArea28
import RegularDissection.OscIntegral28

open MeasureTheory Metric
noncomputable section
namespace RegularDissection.Frame.Central.Kernel
open Direct
variable {G : Diagram} {n : ℕ} {W : Set ℂ} (K : Kernel G n W)
  {f : ℂ → ℝ} {j : ℤ} {M d : ℝ}

theorem variation (support : available G W j f)
    (bound : ∀ x, |f x| ≤ M) (hd : 0 < d) (small : d ≤ G.s/2)
    (hint : Integrable (osc d f)) :
    Integrable (osc d (K.update j f)) ∧
      (∫ x, osc d (K.update j f) x) ≤
        (∫ x, osc d f x) + (160000/9801) * M * volume.real W * (d/G.s) := by
  have hs := G.hs
  have nn : 0 ≤ M := (abs_nonneg _).trans (bound 0)
  have area := body_area G
  have t : 2*d/G.s ≤ 1 := (div_le_iff₀ hs).mpr (by linarith only [small])
  have h : d ≤ (2*d/G.s)*(G.s/2) := le_of_eq (by field_simp)
  obtain ⟨ib,b⟩ := tube (body_compact G) (body_convex G) (ball_in G)
    (by positivity) t hd h
  have sc (x) : |K.rowScale j f x| ≤ (10000/9801)*M :=
    (tighter (K.capacity support x)).trans (mul_le_mul_of_nonneg_left (bound _) (by norm_num))
  obtain ⟨io,e⟩ := oscillation hd (fun i _ => K.positive i) bound sc
    (remove _ _ _ _ (K.enough support)) hint ib
  refine ⟨io,e.trans (add_le_add_right ?_ _)⟩
  have hm : ∑ i ∈ K.paths, K.μ i = volume.real W / volume.real (body G) :=
    K.parts.all_mass _
  rw [hm]
  have hw : 0 ≤ volume.real W := measureReal_nonneg
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (div_nonneg hw area.le)) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

end RegularDissection.Frame.Central.Kernel
