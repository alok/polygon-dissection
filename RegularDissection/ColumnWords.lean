import RegularDissection.Arms

/-! The column relations, independent of the eventual geometric realization.
One extra letter block consists of m identical letters. -/
noncomputable section
namespace RegularDissection.Tri

abbrev Word := List ℤ

inductive Rel (m : ℕ) : Word → Word → Prop
  | refl (u : Word) : Rel m u u
  | symm {u v} : Rel m u v → Rel m v u
  | trans {u v w} : Rel m u v → Rel m v w → Rel m u w
  | join {u v u' v'} : Rel m u v → Rel m u' v' → Rel m (u ++ u') (v ++ v')
  | residue {i j : ℤ} (h : i ≡ j [ZMOD m]) : Rel m [i] [j]
  | power (i : ℤ) : Rel m (List.replicate m i) []
  | flat (i : ℤ) : Rel m [i,i] [i-1,i+1]
  | slope (i : ℤ) : Rel m [i,i-1] [i+1,i-2]

def words (m : ℕ) : Setoid Word where
  r := Rel m
  iseqv := ⟨Rel.refl,Rel.symm,Rel.trans⟩

def Columns (m : ℕ) := Quotient (words m)

namespace Columns
variable {m : ℕ}

def read (m : ℕ) (u : Word) : Columns m := Quotient.mk (words m) u

theorem eq {u v : Word} : read m u = read m v ↔ Rel m u v :=
  ⟨Quotient.exact,fun h => @Quotient.sound Word (words m) u v h⟩

instance : One (Columns m) := ⟨read m []⟩

instance : Mul (Columns m) where
  mul u v := Quotient.liftOn₂ u v (fun w z => read m (w ++ z))
    fun _ _ _ _ h k => eq.mpr (Rel.join h k)

theorem surjective (m : ℕ) : Function.Surjective (read m) :=
  fun w => Quotient.exists_rep w

theorem read_nil : read m [] = 1 := rfl

theorem read_append (u v : Word) : read m (u ++ v) = read m u * read m v := rfl

instance : Monoid (Columns m) where
  mul_assoc u v w := by
    obtain ⟨u,rfl⟩ := surjective m u
    obtain ⟨v,rfl⟩ := surjective m v
    obtain ⟨w,rfl⟩ := surjective m w
    rw [← read_append,← read_append,← read_append,← read_append,List.append_assoc]
  one_mul x := by obtain ⟨u,rfl⟩ := surjective m x; rfl
  mul_one x := by
    obtain ⟨u,rfl⟩ := surjective m x
    rw [← read_nil,← read_append,List.append_nil]

def letter (m : ℕ) (i : ℤ) : Columns m := read m [i]

theorem read_cons (i : ℤ) (w : Word) : read m (i :: w) = letter m i * read m w := rfl

theorem read_replicate (n : ℕ) (i : ℤ) :
    read m (List.replicate n i) = letter m i ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [List.replicate_succ,read_cons,ih,pow_succ']

theorem power (i : ℤ) : letter m i ^ m = 1 := by
  rw [← read_replicate]
  exact eq.mpr (Rel.power _)

theorem left_inverse [NeZero m] (w : Columns m) : ∃ v, v*w = 1 := by
  obtain ⟨u,rfl⟩ := surjective m w
  induction u with
  | nil => exact ⟨1,one_mul _⟩
  | cons i u ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v*letter m i^(m-1),?_⟩
    rw [read_cons,← mul_assoc,mul_assoc v,← pow_succ,Nat.sub_add_cancel
      (Nat.pos_of_ne_zero (NeZero.ne m)),power,mul_one,hv]

instance [NeZero m] : Group (Columns m) where
  inv u := (left_inverse u).choose
  inv_mul_cancel u := (left_inverse u).choose_spec

theorem flat (i : ℤ) : letter m i * letter m i = letter m (i-1) * letter m (i+1) :=
  eq.mpr (Rel.flat _)

theorem slope (i : ℤ) : letter m i * letter m (i-1) = letter m (i+1) * letter m (i-2) :=
  eq.mpr (Rel.slope _)

theorem residue {i j : ℤ} (h : i ≡ j [ZMOD m]) : letter m i = letter m j :=
  eq.mpr (.residue h)

end Columns
end RegularDissection.Tri
