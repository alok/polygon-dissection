import RegularDissection.Stair

/-! Every move is made with an actual, unchanged number of columns.
Reversing a strip exchanges upper and lower profiles. -/
noncomputable section
namespace RegularDissection.Tri

def dual (u : Word) : Word := u.reverse.map Neg.neg

inductive Play (m : ℕ) : Word → Word → Prop
  | refl (u) : Play m u u
  | trans {u v w} : Play m u v → Play m v w → Play m u w
  | join {u v u' v'} : Play m u v → Play m u' v' → Play m (u ++ u') (v ++ v')
  | residue {i j : ℤ} : i ≡ j [ZMOD m] → Play m [i] [j]
  | block (i j : ℤ) : Play m (List.replicate m i) (List.replicate m j)
  | flat (i : ℤ) : Play m (List.replicate (m-2) i ++ [i,i])
      (List.replicate (m-2) i ++ [i-1,i+1])
  | slope (i : ℤ) : Play m ([i,i-1] ++ stair (i-2) (m-2))
      ([i+1,i-2] ++ stair (i-2) (m-2))
  | flip {u v} : Play m u v → Play m (dual v) (dual u)

def reserve (m n : ℕ) : Word := List.replicate (m*n) 0

variable {m : ℕ} {u v w : Word}

@[simp] theorem reserve_len (m n : ℕ) : (reserve m n).length = m*n := List.length_replicate

@[simp] theorem reserve_zero (m : ℕ) : reserve m 0 = [] := by simp [reserve]

@[simp] theorem reserve_one (m : ℕ) : reserve m 1 = List.replicate m 0 := by simp [reserve]

theorem reserve_add (m i j : ℕ) :
    reserve m (i+j) = reserve m i ++ reserve m j := by
  rw [reserve,reserve,reserve,Nat.mul_add,List.replicate_add]

theorem dual_append (u v : Word) : dual (u++v) = dual v ++ dual u := by
  simp [dual]

namespace Play

theorem length (h : Play m u v) : u.length = v.length := by
  induction h <;> simp_all [dual]

theorem left (h : Play m u v) (w : Word) : Play m (w++u) (w++v) := (refl _).join h

theorem right (h : Play m u v) (w : Word) : Play m (u++w) (v++w) := h.join (refl _)

theorem pass (m : ℕ) (i : ℤ) :
    Play m ([i] ++ reserve m 1) (reserve m 1 ++ [i]) := by
  rw [reserve_one]
  have h : [i] ++ List.replicate m i = List.replicate m i ++ [i] := by
    rw [← List.replicate_one (a := i),← List.replicate_add,← List.replicate_add,Nat.add_comm]
  exact ((block (m := m) 0 i).left [i]).trans
    (by rw [h]; exact (block i 0).right _)

theorem pass_back (m : ℕ) (i : ℤ) :
    Play m (reserve m 1 ++ [i]) ([i] ++ reserve m 1) := by
  rw [reserve_one]
  have h : List.replicate m i ++ [i] = [i] ++ List.replicate m i := by
    rw [← List.replicate_one (a := i),← List.replicate_add,← List.replicate_add,Nat.add_comm]
  exact ((block (m := m) 0 i).right [i]).trans
    (by rw [h]; exact (block i 0).left _)

theorem slide (m : ℕ) (u : Word) (k : ℕ) :
    Play m (u ++ reserve m k) (reserve m k ++ u) ∧
    Play m (reserve m k ++ u) (u ++ reserve m k) := by
  have step (w : Word) :
      Play m (w ++ reserve m 1) (reserve m 1 ++ w) ∧
      Play m (reserve m 1 ++ w) (w ++ reserve m 1) := by
    induction w with
    | nil => simp only [List.nil_append,List.append_nil]; exact ⟨refl _,refl _⟩
    | cons i w ih =>
      constructor
      · apply (ih.1.left [i]).trans
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using (pass m i).right w
      refine (show Play m (reserve m 1 ++ i :: w) ([i] ++ (reserve m 1 ++ w)) from ?_).trans
        (ih.2.left [i])
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using (pass_back m i).right w
  induction k with
  | zero => simp only [reserve_zero,List.nil_append,List.append_nil]; exact ⟨refl _,refl _⟩
  | succ k ih =>
    rw [reserve_add]
    constructor
    · simpa only [List.append_assoc] using
        (show Play m ((u ++ reserve m k) ++ reserve m 1) (reserve m k ++ (reserve m 1 ++ u))
          from (ih.1.right _).trans (by rw [List.append_assoc]; exact (step u).1.left _))
    simpa only [List.append_assoc] using
      (show Play m (reserve m k ++ (reserve m 1 ++ u)) ((u ++ reserve m k) ++ reserve m 1)
        from ((step u).2.left _).trans (by rw [← List.append_assoc]; exact ih.2.right _))

end Play
end RegularDissection.Tri
