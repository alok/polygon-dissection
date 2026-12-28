import RegularDissection.StrictDense28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central

/-- Recenter on any nonzero summand. A bounded number of sheets
    contribute even at an arbitrary origin and on the seams. -/
theorem sheets (L : AddSubgroup ℂ) [DiscreteTopology L] {α : Type*}
    {f : α → ℂ → ℝ} {M T : ℝ} (bound : ∀ a x, |f a x| ≤ M)
    (supp : ∀ a x, f a x ≠ 0 → ‖x‖ ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a x, |periodSum L (f a) x| ≤ C := by
  obtain ⟨J,h⟩ := lattice_window L 0 T T
  refine ⟨J.card*|M|,by positivity,?_⟩
  intro a x
  by_cases b : ∀ l : L, f a (x+(l:ℂ)) = 0
  · simp only [periodSum,b,tsum_zero,abs_zero]; positivity
  push Not at b
  obtain ⟨l,p⟩ := b
  rw [← period_add L _ _ l,periodSum]
  have off (k : L) (hk : k ∉ J) : f a (x+l+k)=0 := by
    have t := h k hk _ (supp _ _ p)
    rw [zero_add,add_comm] at t
    by_contra q
    exact t.not_ge (supp _ _ q)
  rw [tsum_eq_sum off]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=J) (f:=fun k : L => |f a (x+l+k)|)
      (g:=fun _ => |M|) fun k _ => (bound _ _).trans (le_abs_self _))

end RegularDissection.Frame.Central
