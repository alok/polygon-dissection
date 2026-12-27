import RegularDissection.BandSlab

/-! Each finite interval of cells cut out by two letters is a finite
union of affine tests. The bounds may depend on both letters. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands

theorem sample_shape (n : ℕ) (a b : ℕ → Glyph) (P : ℤ → ℤ → ℤ → Prop)
    (hf : ∀ k l, {j | P k l j}.Finite) :
    Shape (region n (fun i p j => P (a i p) (b i p) j)) := by
  let piece (i : ℕ) (k l : ℤ) := unit ∩ {p | a i p = k} ∩ {p | b i p = l}
  have he : region n (fun i p j => P (a i p) (b i p) j) =
      ⋃ i ∈ Finset.range n, ⋃ k ∈ (a i).finite.toFinset, ⋃ l ∈ (b i).finite.toFinset,
        ⋃ j ∈ (hf k l).toFinset, (·+vec i j) '' piece i k l := by
    ext z
    simp only [mem_iUnion,Finset.mem_range,Finite.mem_toFinset,mem_ofPred_eq]
    constructor
    · rintro ⟨i,hi,p,hp,j,hj,rfl⟩
      exact ⟨i,hi,a i p,⟨p,rfl⟩,b i p,⟨p,rfl⟩,j,hj,p,⟨⟨hp,rfl⟩,rfl⟩,rfl⟩
    · rintro ⟨i,hi,_,_,_,_,j,hj,p,⟨⟨hp,rfl⟩,rfl⟩,rfl⟩
      exact ⟨i,hi,p,hp,j,hj,rfl⟩
  rw [he]
  refine Shape.finite_union fun i _ => Shape.finite_union fun k _ =>
    Shape.finite_union fun l _ => Shape.finite_union fun j _ => ?_
  exact ((unit_shape.inter ((a i).test k)).inter ((b i).test l)).push _

theorem sample_finite (n : ℕ) (a b : ℕ → Glyph) (f : ℤ → ℤ → ℤ) :
    {j | ∃ i < n, ∃ p : XY, f (a i p) (b i p) = j}.Finite := by
  apply ((Finset.range n).finite_toSet.biUnion (fun i _ =>
    (((a i).finite.prod (b i).finite).image (fun t => f t.1 t.2)))).subset
  rintro _ ⟨i,hi,p,rfl⟩
  exact mem_biUnion (Finset.mem_range.mpr hi : i ∈ Finset.range n)
    ⟨(a i p,b i p),⟨⟨p,rfl⟩,⟨p,rfl⟩⟩,rfl⟩

theorem roof_bound (u v : List Glyph) :
    ∃ b : ℤ, ∀ i < u.length, ∀ p, roof u i p - roof v i p ≤ b := by
  obtain ⟨b,hb⟩ := (sample_finite u.length (entry u) (entry v) (·-·)).bddAbove
  exact ⟨b,fun i hi p => hb (show _ ∈ {j | ∃ k < u.length, ∃ q : XY,
    entry u k q - entry v k q = j} from ⟨i,hi,p,rfl⟩)⟩

end RegularDissection.Bands
