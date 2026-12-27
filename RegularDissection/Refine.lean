import RegularDissection.Basic

open Set
open OddFour (Plane)

namespace RegularDissection

/-- Subdivide the same prototype in every copy. Each new motion is still one isometry. -/
theorem Dissects.refine {ι κ : Type*} {T Q P : Set Plane}
    {g : ι → (Plane ≃ᵢ Plane)} {f : κ → (Plane ≃ᵢ Plane)}
    (h : Dissects T Q g) (d : Dissects Q P f) :
    Dissects T P (fun ij : ι × κ => (f ij.2).trans (g ij.1)) := by
  have images (i : ι) (a : κ) : (f a).trans (g i) '' P = g i '' (f a '' P) :=
    (image_image (g i) (f a) P).symm
  refine ⟨d.1, ?_, ?_⟩
  · rw [Set.iUnion_prod']
    simp only [images, ← image_iUnion, d.2.1, h.2.1]
  rintro ⟨i, a⟩ ⟨j, b⟩ hne
  change Disjoint (interior ((f a).trans (g i) '' P)) (interior ((f b).trans (g j) '' P))
  rw [images, images]
  by_cases hij : i = j
  · subst j
    have hab : a ≠ b := fun e => hne (by rw [e])
    change Disjoint (interior ((g i).toHomeomorph '' (f a '' P)))
      (interior ((g i).toHomeomorph '' (f b '' P)))
    rw [← Homeomorph.image_interior, ← Homeomorph.image_interior]
    exact disjoint_image_of_injective (g i).injective (d.2.2 hab)
  have sub (a : κ) : f a '' P ⊆ Q := d.2.1 ▸ subset_iUnion (fun b => f b '' P) a
  exact (h.2.2 hij).mono (interior_mono (image_mono (sub a))) (interior_mono (image_mono (sub b)))

end RegularDissection
