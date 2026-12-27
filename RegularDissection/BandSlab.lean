import RegularDissection.BandPaved

/-! Regions between integer height functions, using half-open unit cells. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands

abbrev Roof := ℕ → XY → ℤ
def slab (n : ℕ) (f g : Roof) := region n (fun i p j => f i p ≤ j ∧ j < g i p)
def roofLE (n : ℕ) (f g : Roof) := ∀ i < n, ∀ p ∈ unit, f i p ≤ g i p
def liftBy (f : Roof) (h : ℤ) : Roof := fun i p => f i p + h
def entry (u : List Glyph) (i : ℕ) : Glyph := u[i]?.getD 0
def roof (u : List Glyph) : Roof := fun i p => entry u i p

variable {n m i : ℕ} {p : XY} {j : ℤ} {f g h : Roof} {D : Set XY}

theorem mem_slab (hp : p ∈ unit) :
    cell i p j ∈ slab n f g ↔ i < n ∧ f i p ≤ j ∧ j < g i p := mem_region hp

theorem slab_same (n : ℕ) (f : Roof) : slab n f f = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨_,_,_,_,_,⟨hl,hu⟩,rfl⟩
  exact (not_lt.mpr hl) hu

theorem slab_congr {f' g' : Roof}
    (hf : ∀ i < n, ∀ p ∈ unit, f i p = f' i p)
    (hg : ∀ i < n, ∀ p ∈ unit, g i p = g' i p) : slab n f g = slab n f' g' := by
  ext z
  constructor
  · rintro ⟨i,hi,p,hp,j,hh,rfl⟩
    rw [mem_slab hp,← hf i hi p hp,← hg i hi p hp]
    exact ⟨hi,hh⟩
  · rintro ⟨i,hi,p,hp,j,hh,rfl⟩
    rw [mem_slab hp,hf i hi p hp,hg i hi p hp]
    exact ⟨hi,hh⟩

theorem Paved.stack (h₁ : Paved m D (slab n f g)) (h₂ : Paved m D (slab n g h))
    (hf : roofLE n f g) (hg : roofLE n g h) : Paved m D (slab n f h) := by
  have he : slab n f h = slab n f g ∪ slab n g h := by
    ext z
    constructor
    · rintro ⟨i,hi,p,hp,j,⟨hl,hu⟩,rfl⟩
      rw [mem_union,mem_slab hp,mem_slab hp]
      by_cases ht : j < g i p
      · exact .inl ⟨hi,hl,ht⟩
      exact .inr ⟨hi,le_of_not_gt ht,hu⟩
    · rintro (⟨i,hi,p,hp,j,⟨hl,hu⟩,rfl⟩|⟨i,hi,p,hp,j,⟨hl,hu⟩,rfl⟩)
      · exact (mem_slab hp).mpr ⟨hi,hl,hu.trans_le (hg i hi p hp)⟩
      exact (mem_slab hp).mpr ⟨hi,(hf i hi p hp).trans hl,hu⟩
  rw [he]
  refine .union h₁ h₂ (disjoint_left.mpr ?_)
  rintro _ ⟨_,_,_,hp,_,⟨_,hu⟩,rfl⟩ h'
  exact (not_le.mpr hu) ((mem_slab hp).mp h').2.1

theorem Paved.raise (hs : Paved m D (slab n f g)) (r : ℤ) :
    Paved m D (slab n (liftBy f r) (liftBy g r)) := by
  have he : (·+vec 0 r) '' slab n f g = slab n (liftBy f r) (liftBy g r) := by
    ext z
    constructor
    · rintro ⟨_,⟨i,hi,p,hp,j,⟨hl,hu⟩,rfl⟩,rfl⟩
      change cell i p j + vec 0 r ∈ _
      rw [show cell i p j + vec 0 r = cell i p (j+r) by simpa using cell_shift i p j 0 r]
      exact (mem_slab hp).mpr ⟨hi,add_le_add_left hl _,add_lt_add_left hu _⟩
    · rintro ⟨i,hi,p,hp,j,⟨hl,hu⟩,rfl⟩
      refine ⟨cell i p (j-r),(mem_slab hp).mpr ⟨hi,le_sub_iff_add_le.mpr hl,
        sub_lt_iff_lt_add.mpr hu⟩,?_⟩
      simpa using cell_shift i p (j-r) 0 r
  rw [← he]
  exact hs.translate _

end RegularDissection.Bands
