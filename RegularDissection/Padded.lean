import RegularDissection.ColumnsPlay

/-! Permit a temporary reserve of whole blocks. Such a reserve can be
moved past an arbitrary word in either direction. -/
noncomputable section
namespace RegularDissection.Tri
variable {m : ℕ} {u v w x y : Word}

def Padded (m : ℕ) (u v : Word) :=
  ∃ k l : ℕ, Play m (reserve m k ++ u) (reserve m l ++ v)

namespace Padded

theorem of_play (h : Play m u v) : Padded m u v := ⟨0,0,h⟩

theorem refl (u : Word) : Padded m u u := of_play (.refl _)

theorem trans (h : Padded m u v) (g : Padded m v w) : Padded m u w := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨k,l,g⟩ := g
  refine ⟨k+i,j+l,?_⟩
  have he : reserve m k ++ (reserve m j ++ v) = reserve m j ++ (reserve m k ++ v) := by
    rw [← List.append_assoc,← List.append_assoc,← reserve_add,← reserve_add,Nat.add_comm]
  rw [reserve_add,reserve_add,List.append_assoc,List.append_assoc]
  exact (h.left _).trans (by rw [he]; exact g.left _)

theorem right (h : Padded m u v) (w : Word) : Padded m (u++w) (v++w) := by
  obtain ⟨k,l,h⟩ := h
  exact ⟨k,l,by simpa only [List.append_assoc] using h.right w⟩

theorem left (h : Padded m u v) (w : Word) : Padded m (w++u) (w++v) := by
  obtain ⟨k,l,h⟩ := h
  refine ⟨k,l,?_⟩
  have h₁ : Play m (reserve m k ++ (w++u)) (w ++ (reserve m k ++ u)) := by
    simpa only [List.append_assoc] using (Play.slide m w k).2.right u
  have h₂ : Play m (w ++ (reserve m l ++ v)) (reserve m l ++ (w++v)) := by
    simpa only [List.append_assoc] using (Play.slide m w l).1.right v
  exact h₁.trans ((h.left _).trans h₂)

theorem join (h : Padded m u v) (g : Padded m x y) :
    Padded m (u++x) (v++y) := (h.right _).trans (g.left _)

theorem erase (i : ℤ) : Padded m (List.replicate m i) [] := by
  refine ⟨0,1,?_⟩
  rw [reserve_zero,reserve_one,List.nil_append,List.append_nil]
  exact Play.block i 0

theorem insert (i : ℤ) : Padded m [] (List.replicate m i) := by
  refine ⟨1,0,?_⟩
  rw [reserve_zero,reserve_one,List.nil_append,List.append_nil]
  exact Play.block 0 i

theorem cancel_left (hm : 0 < m) (w : Word) (h : Padded m (w++u) (w++v)) :
    Padded m u v := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    apply ih
    have e : List.replicate (m-1) i ++ [i] = List.replicate m i := by
      rw [← List.replicate_one (a := i),← List.replicate_add,Nat.sub_add_cancel hm]
    have g := h.left (List.replicate (m-1) i)
    change Padded m (List.replicate (m-1) i ++ ([i] ++ (w++u)))
      (List.replicate (m-1) i ++ ([i] ++ (w++v))) at g
    rw [← List.append_assoc _ [i] (w++u),← List.append_assoc _ [i] (w++v),e] at g
    simpa only [List.nil_append] using
      ((insert (m := m) i).right (w++u)).trans (g.trans ((erase i).right (w++v)))

theorem cancel_right (hm : 0 < m) (w : Word) (h : Padded m (u++w) (v++w)) :
    Padded m u v := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w i ih =>
    apply ih
    have e : [i] ++ List.replicate (m-1) i = List.replicate m i := by
      rw [← List.replicate_one (a := i),← List.replicate_add,Nat.add_comm,Nat.sub_add_cancel hm]
    rw [← List.append_assoc,← List.append_assoc] at h
    have g := h.right (List.replicate (m-1) i)
    rw [List.append_assoc,List.append_assoc (v++w),e] at g
    simpa only [List.append_nil] using
      ((insert (m := m) i).left (u++w)).trans (g.trans ((erase i).left (v++w)))

end Padded
end RegularDissection.Tri
