import RegularDissection.StrictSigned28

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {s u : Fin m → ℂ → ℝ} {ε β : ℝ}

/-- Even a signed solution only needs a lower bound. -/
theorem UnitFlow.bound (h : UnitFlow G m β s) (a : Fin m) (x : ℂ) :
    |s a x| ≤ 1 + ((m:ℝ)+1)*|β| := by
  have lo (b) : -|β| ≤ s b x := by
    have z := h.1 b x
    split at z
    · exact (neg_abs_le β).trans z
    · rw [z]; exact neg_nonpos.mpr (abs_nonneg _)
  let E := (labels m G.p a.val).erase a
  have cl : E.card ≤ m := card_le_univ _ |>.trans_eq (Fintype.card_fin _)
  have sub : -(m:ℝ)*|β| ≤ ∑ b ∈ E, s b x := by
    have l : -(m:ℝ) ≤ -(E.card:ℝ) := neg_le_neg (Nat.cast_le.mpr cl)
    calc
      _ ≤ -(E.card:ℝ)*|β| := mul_le_mul_of_nonneg_right l (abs_nonneg _)
      _ = ∑ _b ∈ E, -|β| := by rw [sum_const,nsmul_eq_mul,mul_neg,neg_mul]
      _ ≤ _ := sum_le_sum fun b _ => lo b
  have total : (∑ b ∈ E, s b x)+s a x ≤ 1 := by
    unfold E
    rw [sum_erase_add _ _ (by simp [labels]),h.2.1]
    split <;> norm_num
  have n : 0 ≤ (m:ℝ)*|β| := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [lo a,total,sub,n,abs_nonneg β]

theorem UnitFlow.support (h : UnitFlow G m β s) {T : ℝ}
    (dom : ∀ j x, x ∈ G.S j → ‖x‖ ≤ T) (a : Fin m) (x : ℂ) (hx : s a x ≠ 0) :
    ‖x‖ ≤ T := by
  have t := h.1 a x
  split at t
  · rename_i g
    exact dom _ _ g.1
  · exact (hx t).elim

theorem UnitFlow.diff_zero (a : UnitFlow G m β s) (b : UnitFlow G m ε u) :
    (∀ i x, (∑ j ∈ labels m G.p i, (s j x-u j x)) = 0) ∧
    (∀ i y, (∑ j ∈ labels m G.q i,
      (s j (y-ray G.z G.t j.val)-u j (y-ray G.z G.t j.val))) = 0) := by
  constructor <;> intro i x
  · rw [sum_sub_distrib,a.2.1,b.2.1,sub_self]
  · rw [sum_sub_distrib,a.2.2,b.2.2,sub_self]

end RegularDissection.Frame.Central.Schedule
