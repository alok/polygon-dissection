import RegularDissection.Basic
import OddFour.Closure

open Set
open OddFour (Plane Polygonal subset_of_generic)
open scoped Classical

namespace RegularDissection
variable {ι : Type*} {T P B : Set Plane} {f : ι → (Plane ≃ᵢ Plane)}

/-- The target is the closure of its interior. Every test point in the target is
covered once and every test point outside it is missed. -/
theorem dissects_of_dense [Finite ι] (hp : Polygonal P) (ht : closure (interior T) = T)
    (hb : Dense B) (hmem : ∀ x ∈ B, x ∈ T ↔ ∃ i, x ∈ f i '' P)
    (huniq : ∀ x ∈ B, ∀ i j, x ∈ f i '' P → x ∈ f j '' P → i = j) :
    Dissects T P f := by
  have hc : IsClosed T := ht ▸ isClosed_closure
  refine ⟨hp, Subset.antisymm ?_ ?_, ?_⟩
  · refine iUnion_subset fun i => subset_of_generic hb (hp.image_closure_interior (f i)) hc ?_
    exact fun x hx hi => (hmem x hx).mpr ⟨i, hi⟩
  · have hu : IsClosed (⋃ i, f i '' P) :=
      isClosed_iUnion_of_finite fun i => (f i).toHomeomorph.isClosedMap _ hp.closed
    exact subset_of_generic hb ht hu fun x hx h => mem_iUnion.mpr ((hmem x hx).mp h)
  · intro i j hij
    refine Set.disjoint_iff_inter_eq_empty.mpr ?_
    by_contra h
    obtain ⟨x, ⟨hi, hj⟩, hx⟩ := hb.inter_open_nonempty _
      (isOpen_interior.inter isOpen_interior) (Set.ne_empty_iff_nonempty.mp h)
    exact hij (huniq x hx i j (interior_subset hi) (interior_subset hj))

/-- A count of inverse images includes the zero count outside the target. -/
theorem dissects_of_count [Fintype ι] (hp : Polygonal P) (ht : closure (interior T) = T)
    (hb : Dense B) (h : ∀ x ∈ B,
      (Finset.univ.filter fun i => (f i).symm x ∈ P).card = T.indicator (fun _ => 1) x) :
    Dissects T P f := by
  have checks (x : Plane) (hx : x ∈ B) :
      (x ∈ T ↔ ∃ i, x ∈ f i '' P) ∧
      ∀ i j, x ∈ f i '' P → x ∈ f j '' P → i = j := by
    let s := Finset.univ.filter fun i => (f i).symm x ∈ P
    have hi (i : ι) : i ∈ s ↔ x ∈ f i '' P := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Set.ext_iff.mp ((f i).toEquiv.image_eq_preimage_symm P) x).symm
    have hc : s.card = T.indicator (fun _ => 1) x := h x hx
    have hpos : x ∈ T ↔ 0 < s.card := by rw [hc, Set.indicator]; split <;> simp [*]
    have hle : s.card ≤ 1 := by rw [hc, Set.indicator]; split <;> simp
    exact ⟨hpos.trans (Finset.card_pos.trans (exists_congr hi)),
      fun i j h₁ h₂ => Finset.card_le_one_iff.mp hle ((hi i).mpr h₁) ((hi j).mpr h₂)⟩
  exact dissects_of_dense hp ht hb (fun x hx => (checks x hx).1) (fun x hx => (checks x hx).2)

end RegularDissection
