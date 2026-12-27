import RegularDissection.Depth
import RegularDissection.ModTwo

/-! Parity corrections supported at a prescribed depth. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)
  {d s : ℝ} {u v : Signal} {E F J : Set Plane}

theorem twice_zero (u : Signal) : u + u = 0 := funext fun x => CharTwo.add_self_eq_zero (u x)

def Boundary (s d : ℝ) (u : Signal) :=
  ∃ E : Set Plane, PlaneRule (· ∈ E) ∧
    (∀ x ∈ E, deep (a*b) s d x ∧ deep (a*b) s d (D.G x)) ∧
    D.parity E =ᶠ[residual Plane] u

variable {D}
namespace Boundary

theorem zero : D.Boundary s d 0 := by
  refine ⟨∅,OddFour.Rule.const False,by simp,?_⟩
  exact Eventually.of_forall fun _ => by simp [parity,count]

theorem congr (h : D.Boundary s d u) (he : u =ᶠ[residual Plane] v) : D.Boundary s d v := by
  obtain ⟨F,hf,hs,h⟩ := h
  exact ⟨F,hf,hs,h.trans he⟩

theorem add (h : D.Boundary s d u) (h' : D.Boundary s d v) : D.Boundary s d (u+v) := by
  obtain ⟨E,he,hs,h⟩ := h
  obtain ⟨F,hf,ht,h'⟩ := h'
  refine ⟨{x | ¬(x ∈ E ↔ x ∈ F)},he.toggle hf,?_,by rw [D.parity_toggle]; exact h.add h'⟩
  intro x hx
  by_cases h : x ∈ E
  · exact hs _ h
  exact ht _ (of_not_not fun hn => hx (iff_of_false h hn))

theorem sum {ι : Type*} (I : Finset ι) {f : ι → Signal}
    (h : ∀ i, D.Boundary s d (f i)) : D.Boundary s d (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i I hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Boundary

/-- A chain with prescribed endpoints after applying all subgroup copies. -/
def Linked (D : Steps a b) (s d : ℝ) (E F : Set Plane) :=
  D.Boundary s d (copies a b (ink E) + copies a b (ink F))

namespace Linked

theorem same (h : copies a b (ink E) = copies a b (ink F)) : D.Linked s d E F := by
  rw [Linked,h,twice_zero]
  exact Boundary.zero

theorem refl : D.Linked s d E E := same rfl

theorem symm (h : D.Linked s d E F) : D.Linked s d F E := by
  rwa [Linked,add_comm]

theorem trans (h : D.Linked s d E F) (h' : D.Linked s d F J) : D.Linked s d E J := by
  have he := Boundary.add h h'
  rw [← add_assoc,signal_cancel] at he
  exact he

theorem go (he : PlaneRule (· ∈ E))
    (h : ∀ x ∈ E, deep (a*b) s d x ∧ deep (a*b) s d (D.G x)) : D.Linked s d E (D.G '' E) := by
  refine ⟨E,he,h,?_⟩
  rw [D.parity_ends,push_ink,sum_copies]

end Linked
end RegularDissection.Blocks.Steps
