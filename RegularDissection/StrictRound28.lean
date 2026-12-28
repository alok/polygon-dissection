import RegularDissection.StrictOperations28

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable {G : Diagram} {ι : Type*} {f : ℂ → ℝ} {B : Set ℂ}
variable (I : Finset ι) (μ : ι → ℝ) (p : ι → ℂ)

theorem regular_scale (s : volume (frontier B)=0) (a : AlmostContinuous f) :
    AlmostContinuous (scale I μ p B f) := by
  have t : AlmostContinuous (Z I μ p B) := by
    unfold Z
    apply AlmostContinuous.sum
    intro i _
    exact ((AlmostContinuous.const (μ i)).gate s).shift (p i)
  unfold AlmostContinuous at *
  filter_upwards [a,t] with x hx tx
  exact hx.div ((continuousAt_const (y:=(1/2:ℝ))).max tx)
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)))

theorem regular_push (s : volume (frontier B)=0) (a : AlmostContinuous f) :
    AlmostContinuous (push I μ p B f) := by
  apply AlmostContinuous.gate _ s
  apply AlmostContinuous.sum
  intro i _
  exact (AlmostContinuous.const (μ i)).mul (by simpa only [sub_eq_add_neg] using a.shift (-p i))

theorem regular_send (s : volume (frontier B)=0) (a : AlmostContinuous f) (i : ι) :
    AlmostContinuous (send p B f i) := by
  unfold send
  simpa only [add_neg_cancel_right] using ((a.shift (-p i)).gate s).shift (p i)

theorem Schedule.regular_state (R : Schedule G) (a : AlmostContinuous f)
    (j : ℤ) (i : ℕ) : AlmostContinuous (R.state j f i) := by
  induction i with
  | zero => exact a
  | succ i ih =>
    have s := (body_convex G).addHaar_frontier volume
    exact regular_push _ _ _ s (regular_scale _ _ _ s ih)

end RegularDissection.Frame.Central
