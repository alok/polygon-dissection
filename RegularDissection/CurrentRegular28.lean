import RegularDissection.CurrentPartition28
import RegularDissection.StrictRectangles28

open OddFour (Form Rule)
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Central

theorem convex_pos {f : ℂ → ℝ} (F : Form f) : Convex ℝ {x | 0 < f x} := by
  obtain ⟨a,b,c,h⟩ := F
  intro x hx y hy r s hr hs e
  change 0 < f x at hx
  change 0 < f y at hy
  change 0 < f (r • x+s • y)
  have rel : f (r • x+s • y) = r*f x+s*f y := by
    rw [h,h x,h y,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_re,
      Complex.smul_im,Complex.smul_im]
    simp only [smul_eq_mul]
    linear_combination -c*e
  rw [rel]
  rcases hr.eq_or_lt with z|pos
  · rw [← z,zero_mul,zero_add]
    exact mul_pos (by linarith) hy
  exact add_pos_of_pos_of_nonneg (mul_pos pos hx) (mul_nonneg hs hy.le)

theorem regular_mark {U : ℂ → Prop} (reg : Rule U) :
    AlmostContinuous (fun x => (mark U x:ℝ)) := by
  induction reg with
  | @lt f h =>
    have c := (AlmostContinuous.const 1).convex_gate (convex_pos h)
    simpa [mark] using c
  | @neg U _ h =>
    have e : (fun x => (mark (fun z => ¬U z) x:ℝ)) =
        fun x => 1 - (mark U x:ℝ) := by
      funext x
      by_cases h : U x <;> simp [mark,h]
    rw [e]
    exact (AlmostContinuous.const 1).sub h
  | @both U V _ _ a b =>
    have e : (fun x => (mark (fun z => U z ∧ V z) x:ℝ)) =
        fun x => (mark U x:ℝ)*(mark V x:ℝ) := by
      funext x
      by_cases h : U x <;> simp [mark,h]
    rw [e]
    exact a.mul b

theorem Simple.regular {f : ℂ → ℤ} (reg : Simple f) : AlmostContinuous (fun x => (f x:ℝ)) := by
  induction reg with
  | atom h => exact regular_mark h
  | add _ _ a b => simpa only [Pi.add_apply,Int.cast_add] using a.add b
  | neg _ a => simpa only [Pi.neg_apply,Int.cast_neg,zero_sub] using (AlmostContinuous.const 0).sub a

end RegularDissection.Frame.IntegerPath
