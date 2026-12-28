import RegularDissection.OscEdge28

open Finset
noncomputable section
namespace RegularDissection.Frame
open Direct

variable {G : Diagram} {m : ℕ}

theorem Direct.Diagram.linear (G : Diagram) {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (F : ι → ℤ → ℂ → ℝ) (P : Script) (j : ℤ) (x : ℂ) :
    G.flux (fun k u => ∑ a, c a * F a k u) P j x =
      ∑ a, c a * G.flux (F a) P j x := by
  induction P generalizing j x with
  | empty => simp [Diagram.flux]
  | quad e f g l =>
    simp only [Diagram.flux,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  | back P ih => simp only [Diagram.flux,ih,mul_neg,sum_neg_distrib]
  | thenDo P Q ih ih' => simp only [Diagram.flux,ih,ih',mul_add,sum_add_distrib]
  | shift d P ih => exact ih (j+d) x

namespace Central.Schedule
variable {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

theorem Routed.combine (h : R.Routed f P) (c : Fin m → ℝ) (b : Fin m → ℂ)
    (w : Script × ℂ) (i : ℕ) (j : Fin m) :
    (∑' x, R.entry f i w (fun k u => ∑ a : Fin m, c a * hit m a.val (b a) k u) (j,x)) =
      ∑ a : Fin m, c a * ∑' x, R.entry f i w (hit m a.val (b a)) (j,x) := by
  let t := fun a : Fin m => fun x => R.entry f i w (hit m a.val (b a)) (j,x)
  have hs (a : Fin m) : Summable (t a) := (h.finite i w a.val (b a)).prod_factor j
  have z := Summable.tsum_finsetSum (s:=univ) (f:=fun a x => c a*t a x)
    (fun a _ => (hs a).mul_left (c a))
  simp_rw [tsum_mul_left] at z
  refine Eq.trans ?_ z
  apply tsum_congr
  intro x
  unfold t entry
  rw [G.linear c (fun a : Fin m => hit m a.val (b a)),mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem Routed.linearity (h : R.Routed f P) (c : Fin m → ℝ) (b : Fin m → ℂ)
    (i : ℕ) :
    R.row f (fun k u => ∑ a : Fin m, c a * hit m a.val (b a) k u) i =
      ∑ a : Fin m, c a * R.row f (hit m a.val (b a)) i := by
  unfold row
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]
  refine sum_congr rfl fun j _ => ?_
  unfold testFlow
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=(R.K i).paths)]
  refine sum_congr rfl fun w _ => ?_
  refine (congrArg ((R.K i).μ w * ·) (h.combine c b w i j)).trans ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

end Central.Schedule
end RegularDissection.Frame
