import RegularDissection.Basic
import OddFour.Closure
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! A dissection indexed by a product can be grouped when all the small
motions have the same inner factor in each group. An internal seam may
disappear on grouping, so ordinary interiors need a separate argument. -/

open Set
open OddFour (Plane Polygonal)

namespace RegularDissection

variable {ι κ : Type*} {P T : Set Plane}

theorem polygonal_image (h : Polygonal P) (f : Plane ≃ᵢ Plane) : Polygonal (f '' P) := by
  have he (p : List Plane) : convexHull ℝ {y | y ∈ p.map f} =
      f '' convexHull ℝ {x | x ∈ p} := by
    have hh : {y | y ∈ p.map f} = f '' {x | x ∈ p} := by
      ext
      simp only [mem_ofPred_eq, List.mem_map, mem_image]
    rw [hh]
    exact (f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _).symm
  obtain ⟨ps, hn, hp, rfl⟩ := h
  refine ⟨ps.map (List.map f), by simpa using hn, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hlen, hc, hi⟩ := hp p hmem
    rw [he, List.length_map]
    refine ⟨hlen, f.toHomeomorph.isClosedMap _ hc, ?_⟩
    change (interior (f.toHomeomorph '' _)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hi.image _
  · ext x
    simp only [image_iUnion, mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact ⟨p.map f, ⟨p, hp, rfl⟩, by rwa [he]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
      exact ⟨p, hp, by rwa [← he]⟩

theorem polygonal_union [Fintype κ] [Nonempty κ] {p : κ → Set Plane}
    (hp : ∀ j, Polygonal (p j)) : Polygonal (⋃ j, p j) := by
  classical
  choose ps hn hv he using hp
  let l := Finset.univ.toList.flatMap ps
  have hm (q : List Plane) : q ∈ l ↔ ∃ j, q ∈ ps j := by simp [l]
  refine ⟨l, ?_, ?_, ?_⟩
  · obtain ⟨j⟩ := ‹Nonempty κ›
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (hn j)
    exact List.ne_nil_of_mem ((hm q).mpr ⟨j,hq⟩)
  · intro q hq
    obtain ⟨j,hj⟩ := (hm q).mp hq
    exact hv j q hj
  · ext x
    simp only [he, mem_iUnion, hm]
    exact ⟨fun ⟨j,q,hq,hx⟩ => ⟨q,⟨j,hq⟩,hx⟩, fun ⟨q,⟨j,hq⟩,hx⟩ => ⟨j,q,hq,hx⟩⟩

/-- Overlap of the two unions on an open set forces overlap of two constituent
interiors. No finiteness or disjointness within either family is needed. -/
theorem interior_union_disjoint {p : ι → Set Plane} {q : κ → Set Plane}
    (hp : ∀ i, closure (interior (p i)) = p i) (hq : ∀ j, closure (interior (q j)) = q j)
    (hd : ∀ i j, Disjoint (interior (p i)) (interior (q j))) :
    Disjoint (interior (⋃ i, p i)) (interior (⋃ j, q j)) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hx)
  obtain ⟨y, hy', hi'⟩ := mem_closure_iff.mp ((hp i).symm ▸ hi : x ∈ closure (interior (p i)))
    _ isOpen_interior hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hy')
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp ((hq j).symm ▸ hj : y ∈ closure (interior (q j)))
    _ isOpen_interior hi'
  exact Set.disjoint_left.mp (hd i j) hz hz'

/-- Group the second index of a rectangular family of copies. -/
theorem Dissects.group [Fintype κ] [Nonempty κ]
    {f : κ → (Plane ≃ᵢ Plane)} {g : ι → (Plane ≃ᵢ Plane)}
    (h : Dissects T P (fun ij : ι × κ => (f ij.2).trans (g ij.1))) :
    Dissects T (⋃ j, f j '' P) g := by
  have hrow (i : ι) : g i '' (⋃ j, f j '' P) = ⋃ j, (f j).trans (g i) '' P := by
    rw [image_iUnion]
    exact iUnion_congr fun j => image_image (g i) (f j) P
  refine ⟨polygonal_union (fun j => polygonal_image h.1 (f j)), ?_, ?_⟩
  · simp_rw [hrow]
    exact (Set.iUnion_prod' (fun ij : ι × κ => (f ij.2).trans (g ij.1) '' P)).symm.trans h.2.1
  intro i i' hne
  rw [hrow, hrow]
  refine interior_union_disjoint (fun _ => h.1.image_closure_interior _)
    (fun _ => h.1.image_closure_interior _) ?_
  exact fun j j' => h.2.2 (i := (i,j)) (j := (i',j')) (fun e => hne (congrArg Prod.fst e))

end RegularDissection
