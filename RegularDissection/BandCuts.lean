import RegularDissection.BandGlyph

/-! A cut is finite and uses only affine tests. The leaves may be
refined independently. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands

inductive Cut (P : Set XY → Prop) : Set XY → Prop
  | empty : Cut P ∅
  | leaf {S} : Shape S → P S → Cut P S
  | union {S T} : Cut P S → Cut P T → Disjoint S T → Cut P (S ∪ T)

namespace Cut
variable {S T : Set XY} {P Q : Set XY → Prop}

theorem shape (h : Cut P S) : Shape S := by
  induction h with
  | empty => exact .empty
  | leaf h _ => exact h
  | union _ _ _ h h' => exact h.union h'

theorem refine (h : Cut P S) (hr : ∀ T ⊆ S, Shape T → P T → Cut Q T) : Cut Q S := by
  induction h with
  | empty => exact .empty
  | leaf hs hp => exact hr _ (Subset.refl _) hs hp
  | union _ _ hd ih ih' =>
    exact (ih fun t ht => hr _ (ht.trans subset_union_left)).union
      (ih' fun t ht => hr _ (ht.trans subset_union_right)) hd

theorem elim (h : Cut P S) (he : Q ∅)
    (ha : ∀ U V : Set XY, U ∪ V ⊆ S → Shape U → Shape V → Disjoint U V → Q U → Q V → Q (U ∪ V))
    (hl : ∀ T ⊆ S, Shape T → P T → Q T) : Q S := by
  induction h with
  | empty => exact he
  | leaf hs hp => exact hl _ (Subset.refl _) hs hp
  | union h h' hd ih ih' =>
    apply ha _ _ (Subset.refl _) h.shape h'.shape hd
    · exact ih (fun _ _ ht => ha _ _ (ht.trans subset_union_left))
        (fun _ ht => hl _ (ht.trans subset_union_left))
    exact ih' (fun _ _ ht => ha _ _ (ht.trans subset_union_right))
      (fun _ ht => hl _ (ht.trans subset_union_right))

theorem values {ι : Type*} (hs : Shape S) (f : XY → ι)
    (hf : (f '' S).Finite) (ht : ∀ i, Shape {p | f p = i}) :
    Cut (fun T => ∃ i, ∀ p ∈ T, f p = i) S := by
  generalize he : f '' S = t at hf
  induction t, hf using Set.Finite.induction_on generalizing S with
  | empty => rw [Set.image_eq_empty.mp he]; exact .empty
  | @insert a t ha _ ih =>
    have hu : f '' (S \ {p | f p = a}) = t := by
      ext b
      constructor
      · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
        exact (mem_insert_iff.mp (he ▸ mem_image_of_mem f hx)).resolve_left hx'
      intro hb
      obtain ⟨x,hx,rfl⟩ := (show b ∈ f '' S by rw [he]; exact mem_insert_of_mem _ hb)
      exact ⟨x,⟨hx,fun h => ha (h ▸ hb)⟩,rfl⟩
    rw [← inter_union_sdiff S {p | f p = a}]
    exact .union (.leaf (hs.inter (ht a)) ⟨a,fun _ hp => hp.2⟩)
      (ih (hs.diff (ht a)) hu) (disjoint_left.mpr fun _ h h' => h'.2 h.2)

theorem glyph (a : Glyph) (hs : Shape S) :
    Cut (fun T => ∃ j, ∀ p ∈ T, a p = j) S :=
  values hs a (a.finite.subset (image_subset_range _ _)) a.test

end Cut
end RegularDissection.Bands
