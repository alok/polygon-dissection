import RegularDissection.OscCells28
import RegularDissection.OscRot28
import RegularDissection.OscError28

open Finset MeasureTheory Metric
noncomputable section
namespace RegularDissection.Frame.Central.Kernel
open Direct
variable {G : Diagram} {n : ℕ} {W : Set ℂ} (K : Kernel G n W)
  {f : ℂ → ℝ} {j : ℤ} {M d : ℝ}

/-- Reachability of all shifts needed at a given target follows from
    exactly the source-side coverage used for normalisation. -/
theorem needed (support : available G W j f)
    {y : ℂ} (hy : y ∈ body G) (u : ℂ) (hn : f (y-G.rot j u) ≠ 0) : u ∈ W := by
  apply support _ hn
  change -G.rot (-j) (-(y-G.rot j u))+u ∈ body G
  rw [neg_sub,G.rot_sub,← G.rot_shift,neg_add_cancel]
  have z : G.rot 0 u = u := by simp [Diagram.rot,dir,turn]
  rw [z,neg_sub,sub_add_cancel]
  exact body_rot _ _ _ hy

def error (s d : ℝ) (f : ℂ → ℝ) (x : ℂ) :=
  (10000/9801) * (osc d f x + 4.02*(d/s)*|f x|)

theorem compare (support : available G W j f) (bound : ∀ x, |f x| ≤ M)
    (hd : 0 < d) (good : K.w ≤ d) (small : d ≤ G.s/200)
    (hf : Integrable f) (hi : Integrable (osc d f)) {y : ℂ} (hy : y ∈ body G) :
    |(∑ i ∈ K.paths, volume.real (K.E i) * K.rowScale j f (y-jump G j i)) - ∫ x, f x| ≤
      ∫ x, error G.s d f x := by
  have ih : Integrable (error G.s d f) :=
    (hi.add (hf.abs.const_mul (4.02*(d/G.s)))).const_mul (10000/9801)
  have nn (u) : 0 ≤ error G.s d f (y-G.rot j u) := by
    have hs := G.hs
    have a := osc_nonneg hd bound (y-G.rot j u)
    unfold error
    positivity
  rw [← turn_integral G j y f,← turn_integral G j y (error G.s d f)]
  apply K.parts.quadrature (turn_integrable G j y hf) (turn_integrable G j y ih)
    nn (needed support hy)
  intro i hii u hu
  apply K.point_error support bound hd good small
  unfold jump
  rw [sub_sub_sub_cancel_left,norm_sub_rev,← G.rot_sub,G.rot_norm]
  exact (K.parts.near i hii u hu).trans_le good

end RegularDissection.Frame.Central.Kernel
