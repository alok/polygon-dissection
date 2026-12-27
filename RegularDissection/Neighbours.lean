import RegularDissection.Slots

/-! At a vertex the four-a labels enumerate the neighbours once. -/
noncomputable section
open Pentagon SimpleGraph Set
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)

def previous (a : ℕ) [NeZero a] (j : Fin b) : Equiv.Perm (Index a) :=
  (nextIndex a (j-1)).symm

def neighbor (x : Node b) (t : Label a) : Node b :=
  if t.1 then D.model.backward x (previous a x.2 t.2) else D.model.forward x t.2

@[simp] theorem outgoing (x : Node b) (i : Index a) :
    D.neighbor x (false,i) = D.model.forward x i := rfl
@[simp] theorem incoming (x : Node b) (i : Index a) :
    D.neighbor x (true,i) = D.model.backward x (previous a x.2 i) := rfl

theorem before (x : Node b) (i : Index a) :
    D.source x (true,i) = D.source (D.neighbor x (true,i)) (false,previous a x.2 i) := by
  have h := D.same_source (D.model.backward x (previous a x.2 i)) (previous a x.2 i)
  rw [D.model.forward_backward] at h
  change D.source x (true,nextIndex a (x.2-1) ((nextIndex a (x.2-1)).symm i)) = _ at h
  rwa [Equiv.apply_symm_apply] at h

theorem neighbor_injective (x : Node b) : Function.Injective (D.neighbor x) := by
  rintro ⟨_|_,i⟩ ⟨_|_,j⟩ h
  · exact congrArg (Prod.mk false) (D.model.forward_injective _ h)
  · have e := D.model.forward_backward x (previous a x.2 j)
    rw [outgoing,incoming] at h
    exact (D.model.forward_only _ _ _ _ h e).elim
  · have e := D.model.forward_backward x (previous a x.2 i)
    rw [incoming,outgoing] at h
    exact (D.model.forward_only _ _ _ _ h.symm e).elim
  apply congrArg (Prod.mk true)
  apply (previous a x.2).injective
  apply D.model.forward_injective (D.neighbor x (true,i))
  rw [show D.model.forward (D.neighbor x (true,i)) (previous a x.2 i) = x from
    D.model.forward_backward x _,h,incoming,D.model.forward_backward]

theorem neighbor_surjective {x y : Node b} (h : D.model.graph.Adj x y) :
    ∃ t : Label a, D.neighbor x t = y := by
  rcases h with ⟨i,h⟩|⟨i,h⟩
  · exact ⟨(false,i),h⟩
  exact ⟨(true,(previous a x.2).symm i),by rw [incoming,Equiv.apply_symm_apply,← h,
    D.model.backward_forward]⟩

theorem graph_count {E : SimpleGraph (Node b)} (h : E ≤ D.model.graph) (x : Node b) :
    (Finset.univ.filter (fun i => E.Adj x (D.neighbor x i))).card =
    (E.neighborSet x).ncard := by
  let s := Finset.univ.filter (fun i => E.Adj x (D.neighbor x i))
  have he : E.neighborSet x = D.neighbor x '' (s : Set (Label a)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,rfl⟩ := D.neighbor_surjective (h hy)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  rw [he,ncard_image_of_injective _ (D.neighbor_injective x),ncard_coe_finset]

end RegularDissection.Blocks.Steps
