import RegularDissection.Reduce
import Mathlib.Data.Fintype.BigOperators

/-! Edges between cyclically adjacent layers. The displacements may
change with the layer, but the size of each list is constant. -/

open Set SimpleGraph OddFour.Copies

namespace RegularDissection.Matching

structure Layers (A ι : Type*) (b : ℕ) where
  large : 3 ≤ b
  moves : Fin b → ι ↪ A

namespace Layers
variable {b : ℕ} {A ι : Type*} [AddCommGroup A] [NeZero b] (L : Layers A ι b)

def forward (x : A × Fin b) (i : ι) : A × Fin b :=
  (x.1 + L.moves x.2 i, x.2 + 1)

def backward (x : A × Fin b) (i : ι) : A × Fin b :=
  (x.1 - L.moves (x.2-1) i, x.2 - 1)

@[simp] theorem backward_forward (x : A × Fin b) (i : ι) : L.backward (L.forward x i) i = x := by
  simp [backward,forward]

@[simp] theorem forward_backward (x : A × Fin b) (i : ι) : L.forward (L.backward x i) i = x := by
  simp [backward,forward]

private theorem one_ne (h : 3 ≤ b) : (1 : Fin b) ≠ 0 := by
  intro e
  have hv := congrArg Fin.val e
  rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < b by omega), Fin.val_zero] at hv
  omega

private theorem different (h : 3 ≤ b) (j : Fin b) : j+1 ≠ j-1 := by
  intro e
  have he : (1 : Fin b)+1 = 0 := by
    apply add_left_cancel (a := j)
    rw [← add_assoc,e, sub_add_cancel,add_zero]
  have hv := congrArg Fin.val he
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < b by omega),
    Nat.mod_eq_of_lt (show 1+1 < b by omega), Fin.val_zero] at hv
  omega

theorem forward_ne (x : A × Fin b) (i : ι) : L.forward x i ≠ x := by
  intro h
  exact one_ne L.large (add_left_cancel (a := x.2) ((congrArg Prod.snd h).trans (add_zero _).symm))

def graph : SimpleGraph (A × Fin b) where
  Adj x y := (∃ i, L.forward x i = y) ∨ (∃ i, L.forward y i = x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i,e⟩ := h.elim id id
    exact L.forward_ne x i e⟩

theorem adjacent (x : A × Fin b) (i : ι) : L.graph.Adj x (L.forward x i) := Or.inl ⟨i,rfl⟩

theorem degree [Fintype ι] (x : A × Fin b) :
    (L.graph.neighborSet x).ncard = 2 * Fintype.card ι := by
  let f : ι ⊕ ι → A × Fin b := Sum.elim (L.forward x) (L.backward x)
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) h
    · have he : x.1 + L.moves x.2 i = x.1 + L.moves x.2 j := congrArg Prod.fst h
      rw [(L.moves _).injective (add_left_cancel he)]
    · exact (different L.large x.2 (congrArg Prod.snd h)).elim
    · exact (different L.large x.2 (congrArg Prod.snd h.symm)).elim
    have he : x.1 - L.moves (x.2-1) i = x.1 - L.moves (x.2-1) j := congrArg Prod.fst h
    rw [(L.moves _).injective (sub_right_injective he)]
  have hr : L.graph.neighborSet x = range f := by
    ext y
    constructor
    · rintro (⟨i,h⟩|⟨i,h⟩)
      · exact ⟨.inl i,h⟩
      exact ⟨.inr i,by change L.backward x i = y; rw [← h,backward_forward]⟩
    rintro ⟨i|i,rfl⟩
    · exact L.adjacent x i
    exact Or.inr ⟨i,L.forward_backward x i⟩
  rw [hr,ncard_range_of_injective hf,Nat.card_eq_fintype_card,Fintype.card_sum,two_mul]

end Layers
end RegularDissection.Matching
