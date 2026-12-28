import RegularDissection.AxisInterval28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28

/-- Slot lists in any order, including skipped and repeated positions.
    This is a description of the word, not an injectivity assumption. -/
structure Layout {N : ℕ} (T : Data N) (U : Finset (Visit N)) (p f : ℕ) where
  main : Bool → Fin p → Fin N
  fold : Fin f → Fin N
  coverMain : ∀ u ∈ U, T.batch u.slot = false → ∃ j, u.slot = main u.axis j
  coverFold : ∀ u ∈ U, T.batch u.slot = true → ∃ j, u.slot = fold j

variable {N p f : ℕ} {T : Data N} {U : Finset (Visit N)}
    {lo hi β₀ β₁ ε φ : ℝ}

def Fits (T : Data N) (U : Finset (Visit N)) (φ lo hi β₀ β₁ ε : ℝ) :=
  ∀ u ∈ U, T.batch u.slot = false →
    sector lo hi β₀ β₁ ε u.axis u.last φ

theorem aligned (hs : β₁+ε < lo) (hg : hi-lo+2*ε < 2*β₀)
    (ha : Fits T U φ lo hi β₀ β₁ ε) :
    ∃ b t : Bool, ∀ u ∈ U, T.batch u.slot = false → u.axis=b ∧ u.last=t := by
  by_cases h : ∃ u ∈ U, T.batch u.slot = false
  · obtain ⟨v,hv,b⟩ := h
    exact ⟨v.axis,v.last,fun u hu a => same_axis hs hg (ha u hu a) (ha v hv b)⟩
  · exact ⟨false,false,fun u hu a => (h ⟨u,hu,a⟩).elim⟩

theorem slots (L : Layout T U p f) (hs : β₁+ε < lo) (hg : hi-lo+2*ε < 2*β₀)
    (ha : Fits T U φ lo hi β₀ β₁ ε) :
    (U.image (fun u => u.slot)).card ≤ p+f := by
  obtain ⟨b,_,hall⟩ := aligned hs hg ha
  have h : U.image (fun u => u.slot) ⊆ univ.image (L.main b) ∪ univ.image L.fold := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    cases hx : T.batch u.slot with
    | false =>
      obtain ⟨j,he⟩ := L.coverMain u hu hx
      rw [(hall u hu hx).1] at he
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)
    | true =>
      obtain ⟨j,he⟩ := L.coverFold u hu hx
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)
  apply (card_le_card h).trans
  apply (card_union_le _ _).trans
  exact add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))

theorem keys (L : Layout T U p f) (hs : β₁+ε < lo) (hg : hi-lo+2*ε < 2*β₀)
    (ha : Fits T U φ lo hi β₀ β₁ ε) :
    (U.image key).card ≤ 2*(p+f) := by
  have h : U.image key ⊆ (U.image (fun u => u.slot)) ×ˢ (univ : Finset Bool) := by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_univ _⟩
  apply (card_le_card h).trans
  rw [card_product,card_univ,Fintype.card_bool,mul_comm]
  exact Nat.mul_le_mul_left 2 (slots L hs hg ha)

theorem fiber_count (U : Finset (Visit N)) :
    U.card = ∑ k ∈ U.image key, (U.filter fun u => key u=k).card := by
  have g : ∀ u ∈ U, key u ∈ U.image key := fun u hu => mem_image_of_mem _ hu
  simpa using (sum_fiberwise_of_maps_to g (fun _ => (1:ℕ))).symm

end RegularDissection.Frame.Phase28
