import RegularDissection.RayAxes

/-! Start one ray at each end of a bar. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Tri
variable {n s : ℕ} {A : Plane} {F : Point → Weight} {b : Bool}

def barPoint (s : ℕ) : Option (Option (Fin s)) → Point
  | none => (0,0)
  | some none => (0,s+1)
  | some (some j) => (0,j.val+1)

theorem bar_inj (s : ℕ) : Function.Injective (barPoint s) := by
  rintro (_|(_|i)) (_|(_|j)) <;> simp [barPoint] <;> omega

theorem bar_range (s : ℕ) : range (barPoint s) = bar (s+2) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨(_|(_|j)),he⟩ <;> simp [barPoint] at he <;>
      simp only [bar,panel,Col,Pi.zero_apply,mem_ofPred_eq] <;> omega
  rintro ⟨hx,hy⟩
  have h : x = 0 := by unfold Col at hx; omega
  subst x
  change 0 ≤ y ∧ y < ((s+2:ℕ):ℤ) at hy
  by_cases h : y = 0
  · subst y; exact ⟨none,rfl⟩
  by_cases he : y = s+1
  · subst y; exact ⟨some none,rfl⟩
  exact ⟨some (some ⟨(y-1).toNat,by omega⟩),by simp [barPoint]; omega⟩

theorem Grid.bar [NeZero n] (h : Grid n A b F) (hA : reflectLinear A = -A) (s : ℕ) :
    Pack n s A F (Tri.bar (s+2)) := by
  apply Pack.of_index _ (bar_inj s) (bar_range s)
  have h₁ := h.up.start s (h.rule (0,0))
  have h₂ := (h.up.neg hA).start s (h.rule (0,s+1))
  have he : (∑ j : Fin s, face n (!b) (F (step (0,s+1) (-(0,1)) j))) =
      ∑ j : Fin s, face n (!b) (F (0,j.val+1)) := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := s)) (fun j => face n (!b) (F (0,j.val+1)))]
    apply Finset.sum_congr rfl
    intro i _
    have hx : step (0,s+1) (-(0,1)) i = (0,((Fin.revPerm i).val:ℤ)+1) := by
      change _ = (0,((i.rev).val:ℤ)+1)
      simp [step,Fin.val_rev]; omega
    exact congrArg (fun x => face n (!b) (F x)) hx
  rw [he] at h₂
  simp only [step,mul_zero,mul_one,zero_add] at h₁
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [barPoint]
  convert h₁.add h₂ using 1
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  simp_rw [face_pair]
  abel

end RegularDissection.Tri
