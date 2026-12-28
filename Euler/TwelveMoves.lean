import Euler.Whole
import Euler.TwelveBase

namespace RegularDissection.Euler396.Twelve
open Seven

def row (j : ℕ) : List Placement :=
  [⟨turns j,j,false,zero⟩,
   ⟨fun x => turns (j+1) (reverse x),j+1,true,zero⟩,
   ⟨fun x => turns j (translated (turn1 x)),j+1,false,turns j offset⟩]

def nine := (row 0 ++ row 4) ++ row 8

theorem row_valid (j : ℕ) : ∀ m ∈ row j, valid r m := by
  have hz : pt r zero = 0 := by simp [pt,zero]
  simp only [row,List.forall_mem_cons]
  refine ⟨?_,?_,?_,by simp⟩
  · intro x
    simp [turns_eq,act,hz]
  · intro x
    simp [turns_eq,act,hz,Twelve.flip_eq]
  · intro x
    simp [turns_eq,act,translate_eq,one_step,pow_succ,mul_add,mul_assoc]

theorem nine_valid : ∀ m ∈ nine, valid r m := by
  rw [nine,List.forall_mem_append,List.forall_mem_append]
  exact ⟨⟨row_valid 0,row_valid 4⟩,row_valid 8⟩

end RegularDissection.Euler396.Twelve
