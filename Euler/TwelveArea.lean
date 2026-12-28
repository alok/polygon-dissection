import Euler.TwelveBase
import RegularDissection.PairFlat

/-! The sign checks use only two rational bounds for √3. Zero means that
both coefficients vanish. No check of approximate coordinates is used. -/
noncomputable section
open Pentagon
open scoped ComplexConjugate
namespace RegularDissection.Euler396.Twelve
open Seven Glide

abbrev Pair := ℤ × ℤ

def eval (x : Pair) : ℝ := x.1 + Real.sqrt 3 * x.2
def prod (x y : Pair) : Pair :=
  (x.1*y.1 + 3*x.2*y.2,x.1*y.2 + x.2*y.1)
def firstCoord (x : Seed) : Pair := (x.c-x.e+2*x.a,x.b)
def secondCoord (x : Seed) : Pair := (x.d-x.b,x.e-x.a)
def cross (t : Tr) : Pair :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  prod (firstCoord b-firstCoord a) (secondCoord c-secondCoord a) -
    prod (secondCoord b-secondCoord a) (firstCoord c-firstCoord a)

def positiveTest (t : Tr) : Bool :=
  let x := cross t
  decide (0 < 10*x.1+17*x.2 ∧ 0 < 10*x.1+18*x.2)

def flatTest (t : Tr) : Bool := decide (cross t = (0,0))

theorem eval_sub (x y : Pair) : eval (x-y) = eval x - eval y := by
  simp [eval]
  ring

theorem eval_prod (x y : Pair) : eval (prod x y) = eval x * eval y := by
  simp [eval,prod]
  linear_combination -((x.2:ℝ)*y.2)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem eval_first (x : Seed) : eval (firstCoord x) = first (Real.sqrt 3) x := by
  simp only [eval,firstCoord,first,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(x.a:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem eval_second (x : Seed) : eval (secondCoord x) = second (Real.sqrt 3) x := by
  simp [eval,secondCoord,second]
  ring

theorem exact_area (t : Tr) :
    Whole.signed r t = eval (cross t) * (r:ℂ).im := by
  have hu : (r:ℂ)*conj (r:ℂ) = 1 := unit_star r
  rw [Whole.signed,oriented hu,cosine]
  simp only [det,cross,eval_sub,eval_prod,eval_first,eval_second]

theorem positive_of_test {Q : List Tr} (h : Q.all positiveTest = true) : positive r Q := by
  intro t ht
  have hi : 0 < (r:ℂ).im := by
    rw [root_eq]
    have hp := positive_wedge (by decide : 3 ≤ 12)
    rw [side_cycle] at hp
    simpa [side,area] using hp
  change 0 < Whole.signed r t
  rw [exact_area]
  refine mul_pos ?_ hi
  have hc := List.all_eq_true.mp h t ht
  simp only [positiveTest,decide_eq_true_eq] at hc
  have h₁ : (0:ℝ) < 10*(cross t).1+17*(cross t).2 := by exact_mod_cast hc.1
  have h₂ : (0:ℝ) < 10*(cross t).1+18*(cross t).2 := by exact_mod_cast hc.2
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hl : 17 < 10*Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hu : 10*Real.sqrt 3 < 18 := by nlinarith
  unfold eval
  rcases le_total (0:ℝ) (cross t).2 with hp|hp
  · linarith [mul_le_mul_of_nonneg_right hl.le hp]
  · linarith [mul_le_mul_of_nonpos_right hu.le hp]

theorem flat_of_test {Z : List Tr} (h : Z.all flatTest = true) :
    ∀ t ∈ Z, Whole.signed r t = 0 := by
  intro t ht
  have hz := of_decide_eq_true (List.all_eq_true.mp h t ht : decide (cross t = (0,0)) = true)
  simp [exact_area,hz,eval]

end RegularDissection.Euler396.Twelve
