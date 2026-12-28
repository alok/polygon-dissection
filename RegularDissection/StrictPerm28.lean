import RegularDissection.StrictDivergence28

open Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule

variable {m p : ℕ}

theorem circle_diff (j a : Fin m) : (m:ℤ) ∣ (j.val:ℤ)+a.val-(j+a).val := by
  apply Int.modEq_iff_dvd.mp
  unfold Int.ModEq
  rw [Fin.val_add,Int.natCast_emod,Int.natCast_add,Int.emod_emod]

theorem rotated_row [NeZero m] (hp : p ∣ m) (j : Fin m) (i : ℤ) (w : Fin m → ℝ) :
    ∑ a ∈ labels m p i, w (j+a) = ∑ a ∈ labels m p (j.val+i), w a := by
  unfold labels
  rw [sum_filter,sum_filter]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft j)
    (fun b => if (p:ℤ) ∣ (b.val:ℤ)-(j.val+i) then w b else 0))
  apply sum_congr rfl
  intro a _
  have d : (p:ℤ) ∣ (j.val:ℤ)+a.val-(j+a).val :=
    dvd_trans (by exact_mod_cast hp) (circle_diff _ _)
  have e : (p:ℤ) ∣ (a.val:ℤ)-i ↔ (p:ℤ) ∣ ((j+a).val:ℤ)-(j.val+i) := by
    constructor
    · intro h
      rw [show ((j+a).val:ℤ)-(j.val+i)=a.val-i-(j.val+a.val-(j+a).val) by ring]
      exact dvd_sub h d
    · intro h
      convert dvd_add h d using 1
      ring
  simp only [Equiv.coe_addLeft,e]
  rfl

end RegularDissection.Frame.Central.Schedule
