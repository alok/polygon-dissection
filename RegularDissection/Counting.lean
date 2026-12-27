import RegularDissection.Multiplicity
import RegularDissection.Tiling

/-! A polygonal tiling gives the corresponding multiplicity identity away
from the seams. -/

noncomputable section
open Set Pentagon Filter
open scoped Classical

namespace RegularDissection
variable {ι : Type*} [Fintype ι] {T P : Set Plane}

theorem off_boundary (hc : closure (interior P) = P) :
    ∀ᶠ x in residual Plane, x ∈ P → x ∈ interior P := by
  have h : Dense (interior P ∪ (closure (interior P))ᶜ) := by
    apply dense_iff_inter_open.mpr
    rintro U ho ⟨x,hx⟩
    by_cases he : x ∈ closure (interior P)
    · obtain ⟨y,hy,h⟩ := mem_closure_iff.mp he U ho hx
      exact ⟨y,hy,Or.inl h⟩
    exact ⟨x,hx,Or.inr he⟩
  apply Filter.Eventually.mono (residual_of_dense_open
    (isOpen_interior.union isClosed_closure.isOpen_compl) h)
  intro x hx hp
  exact hx.resolve_right (not_not.mpr (hc.symm ▸ hp))

theorem Tiling.count {p : ι → Set Plane} (h : Tiling T p) :
    (∑ i, mark (p i)) =ᶠ[residual Plane] mark T := by
  have hb : ∀ᶠ x in residual Plane, ∀ i, x ∈ p i → x ∈ interior (p i) :=
    eventually_all.mpr fun i => off_boundary (h.polygonal i).closure_interior
  filter_upwards [hb] with x hx
  rw [Finset.sum_apply, ← h.cover]
  by_cases hm : x ∈ ⋃ i, p i
  · rw [mark_apply, ite_eq_left hm]
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), mark_apply, ite_eq_left hi]
    intro j _ hji
    rw [mark_apply, ite_eq_right (fun hj => Set.disjoint_left.mp (h.separated hji) (hx j hj) (hx i hi))]
  · rw [mark_apply, ite_eq_right hm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [mark_apply, ite_eq_right (fun hi => hm (mem_iUnion.mpr ⟨i,hi⟩))]

theorem Dissects.count {f : ι → (Plane ≃ᵢ Plane)} (h : Dissects T P f) :
    total f (mark P) =ᶠ[residual Plane] mark T := by
  have he (g : Plane ≃ᵢ Plane) (x : Plane) : mark P (g.symm x) = mark (g '' P) x := by
    have hm : g.symm x ∈ P ↔ x ∈ g '' P := by
      refine ⟨fun hx => ⟨_,hx,g.apply_symm_apply x⟩, ?_⟩
      rintro ⟨y,hy,rfl⟩
      rwa [g.symm_apply_apply]
    rw [mark_apply, mark_apply, hm]
  filter_upwards [h.tiling.count] with x hx
  simpa only [total, he, Finset.sum_apply] using hx

end RegularDissection
