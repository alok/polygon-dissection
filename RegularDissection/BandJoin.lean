import RegularDissection.BandVertical

/-! Horizontal concatenation does not change either height profile. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m n k : ℕ} {D : Set XY} {f g h l F G : Roof} {u v : List Glyph} {i : ℕ}

theorem entry_left (hi : i < u.length) : entry (u++v) i = entry u i := by
  simp only [entry,List.getElem?_append_left hi]

theorem entry_right (u v : List Glyph) (i : ℕ) :
    entry (u++v) (u.length+i) = entry v i := by
  simp only [entry,List.getElem?_append_right (by omega : u.length ≤ u.length+i),
    Nat.add_sub_cancel_left]

theorem entry_replicate (a : Glyph) (hi : i < n) : entry (List.replicate n a) i = a := by
  simp [entry,List.getElem?_eq_getElem (by simpa using hi : i < (List.replicate n a).length)]

theorem cell_move (i : ℕ) (p : XY) (j : ℤ) (n : ℕ) :
    cell i p j + vec n 0 = cell (n+i) p j := by
  simpa only [add_zero,add_comm n i] using cell_shift i p j n 0

theorem Paved.join (ha : Paved m D (slab n f g)) (hb : Paved m D (slab k h l))
    (hl : ∀ i < n, F i = f i ∧ G i = g i)
    (hr : ∀ i < k, F (n+i) = h i ∧ G (n+i) = l i) :
    Paved m D (slab (n+k) F G) := by
  have he : slab (n+k) F G = slab n f g ∪ (·+vec n 0) '' slab k h l := by
    ext z
    constructor
    · rintro ⟨i,hi,p,hp,j,hh,rfl⟩
      by_cases ht : i < n
      · left
        rw [(hl i ht).1,(hl i ht).2] at hh
        exact (mem_slab hp).mpr ⟨ht,hh⟩
      right
      let a := i-n
      have ha' : a < k := by unfold a; omega
      have hna : n+a = i := by unfold a; omega
      rw [← hna,(hr a ha').1,(hr a ha').2] at hh
      exact ⟨cell a p j,(mem_slab hp).mpr ⟨ha',hh⟩,by simpa only [hna] using cell_move a p j n⟩
    · rintro (⟨i,hi,p,hp,j,hh,rfl⟩|⟨_,⟨i,hi,p,hp,j,hh,rfl⟩,rfl⟩)
      · rw [mem_slab hp,(hl i hi).1,(hl i hi).2]
        exact ⟨by omega,hh⟩
      change cell i p j + vec n 0 ∈ _
      rw [cell_move,mem_slab hp,(hr i hi).1,(hr i hi).2]
      exact ⟨by omega,hh⟩
  rw [he]
  refine .union ha (hb.translate _) (disjoint_left.mpr ?_)
  rintro _ ⟨i,hi,p,hp,j,_,rfl⟩ ⟨_,⟨a,_,q,hq,r,_,rfl⟩,hs⟩
  change cell a q r + vec n 0 = cell i p j at hs
  rw [cell_move] at hs
  have := (cell_inj hq hp hs).1
  omega

end RegularDissection.Bands
