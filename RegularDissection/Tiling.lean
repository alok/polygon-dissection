import RegularDissection.Group

/-! Intermediate tilings may have several different shapes. -/
open Set
open OddFour (Plane Polygonal)

namespace RegularDissection

/-- A polygonal tiling. Congruence is imposed by `Dissects` when we assemble
the actual pieces. -/
structure Tiling {ι : Type*} (T : Set Plane) (p : ι → Set Plane) : Prop where
  polygonal : ∀ i, Polygonal (p i)
  cover : (⋃ i, p i) = T
  separated : Pairwise fun i j => Disjoint (interior (p i)) (interior (p j))

variable {ι κ : Type*} {T P : Set Plane} {p : ι → Set Plane}

theorem Dissects.tiling {g : ι → (Plane ≃ᵢ Plane)} (h : Dissects T P g) :
    Tiling T (fun i => g i '' P) :=
  ⟨fun i => polygonal_image h.1 (g i), h.2.1, h.2.2⟩

namespace Tiling

theorem reindex (h : Tiling T p) (e : κ ≃ ι) : Tiling T (fun j => p (e j)) :=
  ⟨fun j => h.polygonal (e j), (e.surjective.iUnion_comp p).trans h.cover,
    fun _ _ hij => h.separated (e.injective.ne hij)⟩

theorem move (h : Tiling T p) (g : Plane ≃ᵢ Plane) :
    Tiling (g '' T) (fun i => g '' p i) := by
  refine ⟨fun i => polygonal_image (h.polygonal i) g, ?_, ?_⟩
  · rw [← image_iUnion, h.cover]
  intro i j hne
  change Disjoint (interior (g.toHomeomorph '' p i)) (interior (g.toHomeomorph '' p j))
  rw [← Homeomorph.image_interior, ← Homeomorph.image_interior]
  exact disjoint_image_of_injective g.injective (h.separated hne)

theorem refine (h : Tiling T p) {q : ι → κ → Set Plane} (d : ∀ i, Tiling (p i) (q i)) :
    Tiling T (fun ij : ι × κ => q ij.1 ij.2) := by
  refine ⟨fun a => (d a.1).polygonal a.2, ?_, ?_⟩
  · rw [Set.iUnion_prod']
    simp_rw [fun i => (d i).cover, h.cover]
  rintro ⟨i,j⟩ ⟨u,v⟩ hne
  by_cases hi : i = u
  · subst u
    exact (d i).separated (show j ≠ v from fun e => hne (by rw [e]))
  have sub (a : ι) (b : κ) : q a b ⊆ p a := (d a).cover ▸ subset_iUnion (q a) b
  exact (h.separated hi).mono (interior_mono (sub i j)) (interior_mono (sub u v))

theorem group [Fintype κ] [Nonempty κ] {q : ι → κ → Set Plane}
    (h : Tiling T (fun ij : ι × κ => q ij.1 ij.2)) :
    Tiling T (fun i => ⋃ j, q i j) := by
  refine ⟨fun i => polygonal_union (fun j => h.polygonal (i,j)), ?_, ?_⟩
  · rw [← h.cover, Set.iUnion_prod']
  intro i u hne
  refine interior_union_disjoint (fun j => (h.polygonal (i,j)).closure_interior)
    (fun v => (h.polygonal (u,v)).closure_interior) ?_
  exact fun j v => h.separated (i := (i,j)) (j := (u,v)) (fun e => hne (congrArg Prod.fst e))

theorem assemble [Fintype κ] [Nonempty κ] {g : ι → (Plane ≃ᵢ Plane)} {q : κ → Set Plane}
    (hq : ∀ j, Polygonal (q j)) (h : Tiling T (fun ij : ι × κ => g ij.1 '' q ij.2)) :
    Dissects T (⋃ j, q j) g := by
  have d := group (q := fun i j => g i '' q j) h
  simp_rw [← image_iUnion] at d
  exact ⟨polygonal_union hq, d.cover, d.separated⟩

end Tiling
end RegularDissection
