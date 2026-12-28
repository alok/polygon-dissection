import RegularDissection.WholeMoves
import RegularDissection.SevenPositive

/-! Recover the old five placements with the new variable list theorem.
No use of Seven.dissect or of the old dissection theorem. -/
noncomputable section
open OddFour (root polygon)
namespace RegularDissection.Whole
open Seven Glide

def fiveRows : List Placement :=
  [⟨base,0,false,0⟩,⟨once,1,false,0⟩,⟨twice,2,false,0⟩,⟨plus,0,false,2⟩,⟨flip,1,true,2⟩]

theorem five_fits (u : Circle) : ∀ m ∈ fiveRows, Fits u m := by
  simp only [fiveRows,List.forall_mem_cons]
  exact ⟨base_eq u,once_eq u,twice_eq u,plus_eq u,flip_eq u,by simp⟩

theorem five_boundary (Q : List Tr) (k : ℤ) :
    table fiveRows Q ++ rims k = boundary Q k := by
  simp [table,fiveRows,edges,boundary,List.append_assoc]

theorem old_family (u : Circle) (t : ℕ) :
    family u 3 (2*t) fiveRows = moves u t := by
  funext i
  rcases i with ⟨j,l⟩
  change Fin 5 at l
  fin_cases l <;> rfl

theorem five_dissect {t k : ℕ} {u : Circle} {Q : List Tr}
    (ht : 0 < t) (hk : 0 < k) (hr : (u:ℂ) = root (6*t))
    (h : positive u Q) (hc : cancels (boundary Q k) = true) :
    Dissects (polygon (6*t)) (Seven.prototype u Q k hk)
      (fun i => normalized (s := (k:ℝ)) (by positivity) (moves u t i)) := by
  rw [← old_family]
  apply Whole.dissect (by omega) hk hr h (five_fits u) (rims k)
  · intro E
    rw [show 6*t = 3*(2*t) by omega]
    exact Seven.rim_eq _ _ _ E
  · intro z
    rw [five_boundary]
    have hp : ((u:ℂ)^3)^t = -1 := by rw [hr]; exact turn_cycle ht
    exact (orbit_laws hp (crossing_reverse z) (crossing_along z)).balanced (unit_star u) hc

theorem recovered {t : ℕ} (ht : 0 < t) :
    Dissects (polygon (6*t)) (Seven.prototype (root (6*t)) seven 10 (by decide))
      (fun i => normalized (s := 10) (by norm_num) (moves (Seven.step (6*t)) t i)) := by
  have h := five_dissect (u := Seven.step (6*t)) ht (by decide : 0 < 10)
    (Seven.step_eq _) (by rw [Seven.step_eq]; exact good (by omega)) (Q := seven) checked
  simpa only [Nat.cast_ofNat,Seven.step_eq] using h

end RegularDissection.Whole
