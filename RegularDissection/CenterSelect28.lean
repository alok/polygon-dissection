import RegularDissection.CenterRules28

open OddFour (Rule)
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Center

/-- Keep the first successful element of a finite family. -/
theorem select_one {I : Type*} [Fintype I] (P : I → ℂ → Prop) (good : ∀ i, Rule (P i)) :
    ∃ Q : I → ℂ → Prop, (∀ i, Rule (Q i)) ∧
      (∀ i x, Q i x → P i x) ∧ (∀ i j x, Q i x → Q j x → i=j) ∧
      (∀ x, (∃ i, P i x) → ∃ i, Q i x) := by
  let rank := Fintype.equivFin I
  refine ⟨fun i x => P i x ∧ ∀ j, P j x → rank i ≤ rank j,?_,fun _ _ h => h.1,?_,?_⟩
  · intro i
    exact (good i).both (Rule.every fun j => (good j).implies (Rule.const _))
  · intro i j x a b
    exact rank.injective (le_antisymm (a.2 j b.1) (b.2 i a.1))
  intro x h
  let J := univ.filter (fun i => P i x)
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,best⟩ := J.exists_min_image rank
    (show J.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
  exact ⟨j,(mem_filter.mp hj).2,fun k hk => best k (mem_filter.mpr ⟨mem_univ k,hk⟩)⟩

end RegularDissection.Frame.Center
