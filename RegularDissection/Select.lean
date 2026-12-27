import RegularDissection.Neighbours
import RegularDissection.Multiplicity

/-! Exact incidence counts before taking a generic test set. -/
noncomputable section
open Pentagon SimpleGraph Set
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)
    (E : Set Plane) (p : Plane)

def count (x : Plane) := (Finset.univ.filter (fun t => D.slot t x ∈ E)).card

def selected : SimpleGraph (Node b) where
  Adj x y := (∃ i, D.model.forward x i = y ∧ D.source x (false,i) p ∈ E) ∨
    (∃ i, D.model.forward y i = x ∧ D.source y (false,i) p ∈ E)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i,e,_⟩ := h.elim id id
    exact D.model.forward_ne x i e⟩

theorem selected_le : D.selected E p ≤ D.model.graph := by
  rintro x y (⟨i,h,_⟩|⟨i,h,_⟩)
  · exact Or.inl ⟨i,h⟩
  exact Or.inr ⟨i,h⟩

theorem selected_forward (x : Node b) (i : Index a) :
    (D.selected E p).Adj x (D.model.forward x i) ↔ D.source x (false,i) p ∈ E := by
  refine ⟨?_,fun h => Or.inl ⟨i,rfl,h⟩⟩
  rintro (⟨j,h,hj⟩|⟨j,h,_⟩)
  · rwa [D.model.forward_injective x h] at hj
  exact (D.model.forward_only x _ i j rfl h).elim

theorem selected_iff (x : Node b) (t : Label a) :
    (D.selected E p).Adj x (D.neighbor x t) ↔ D.source x t p ∈ E := by
  rcases t with ⟨_|_,i⟩
  · exact D.selected_forward E p x i
  have h := D.selected_forward E p (D.neighbor x (true,i)) (previous a x.2 i)
  rw [← D.before,incoming,D.model.forward_backward,adj_comm] at h
  exact h

theorem selected_count (x : Node b) :
    ((D.selected E p).neighborSet x).ncard = D.count E (base a x p) := by
  rw [← D.graph_count (D.selected_le E p)]
  simp only [count,D.selected_iff,D.source_apply]

theorem count_total (x : Plane) :
    D.count E x = total (fun t => (D.slot t).symm) (mark E) x := by
  simp [count,total,Finset.sum_boole]

end RegularDissection.Blocks.Steps
