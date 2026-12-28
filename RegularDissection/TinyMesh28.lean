import RegularDissection.DirectChord28
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

def step := (G.p:ℝ)*G.t
def width (r : ℤ) := G.z*(1-dir (G.q*G.t) r)

theorem single_step (fine : G.err ≤ G.s/104) :
    0 < G.step ∧ G.step/2 ≤ ‖G.diff G.p‖ ∧ ‖G.diff G.p‖ ≤ G.step ∧ G.step ≤ 1/208 := by
  have hp : 0 < G.step := G.mesh.1
  have hc := (div_le_iff₀ G.hs).mpr (show G.err ≤ 1/104*G.s by linarith)
  have k : G.step ≤ 1/208 := by unfold step; linarith only [hc,G.mesh.2]
  have d : G.diff G.p = 1-turn G.step := by simp [diff,dir,step]
  refine ⟨hp,?_,?_,k⟩
  · have u := Complex.abs_im_le_norm (turn G.step-1)
    rw [norm_sub_rev,Complex.sub_im,Complex.one_im,sub_zero,turn,
        Complex.exp_ofReal_mul_I_im] at u
    have a : G.step^2 ≤ 1/100 := by nlinarith
    have e : G.step/2 ≤ Real.sin G.step := by
      apply le_trans _ (Real.sin_ge_sub_cube hp.le)
      nlinarith [mul_le_mul_of_nonneg_right a hp.le]
    rw [d]
    exact e.trans ((le_abs_self _).trans u)
  · rw [d,norm_sub_rev]
    simpa [turn,abs_of_pos hp] using dist G.step 0

/-- Pick one target-layer difference once. The strict upper bound uses
the source mesh contribution to the initial rounding allowance. -/
theorem fixed_width (enough : G.err ≤ G.s) : ∃ r : ℤ, 0 < ‖G.width r‖ ∧ G.err ≤ 2*‖G.width r‖ ∧
    2*‖G.width r‖ < 3*G.err := by
  have hp := G.mesh.1
  have hq := mul_pos (Nat.cast_pos.mpr G.hq) G.ht
  have t := G.hs.trans_le G.len
  have fine : 2*(G.p*G.t)+G.q*G.t ≤ 1.02 := by
    apply le_of_mul_le_mul_left _ t
    change G.err ≤ _
    linarith only [enough,G.len,G.hs]
  obtain ⟨r,hr⟩ := chord hq (by linarith : 0 ≤ 2*(G.p*G.t)+G.q*G.t) fine
  obtain ⟨a,b⟩ := abs_le.mp hr
  refine ⟨r,?_⟩
  unfold width err
  rw [norm_mul]
  have k := mul_pos t hp
  have l := mul_pos t hq
  have e := mul_le_mul_of_nonneg_left a t.le
  have f := mul_le_mul_of_nonneg_left b t.le
  constructor
  · linarith only [k,l,e]
  exact ⟨by linarith only [k,e],by linarith only [k,f]⟩

end RegularDissection.Frame.Direct.Diagram
