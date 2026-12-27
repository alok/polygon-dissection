import RegularDissection.BandHorizontal

/-! The abstract list relation is realized by physical rises in both
directions. A rise always goes upward, even in the reverse comparison. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} {D : Set XY} {u v w : List Glyph}

def both (m : ℕ) (D : Set XY) (u v : List Glyph) := Up m D u v ∧ Up m D v u

theorem Up.trans (hu : Up m D u v) (hv : Up m D v w) : Up m D u w := by
  obtain ⟨_,a⟩ := hu
  obtain ⟨_,b⟩ := hv
  exact ⟨_,a.trans b⟩

theorem entry_special (a c : Glyph) (j l i : ℕ) (hi : i < j+1+l) :
    entry (List.replicate j a ++ [c] ++ List.replicate l a) i =
      if i = j then c else a := by
  let u := List.replicate j a
  have hl : (u++[c]).length = j+1 := by simp [u]
  change entry (u++[c]++List.replicate l a) i = _
  by_cases ht : i < j+1
  · rw [entry_left (by omega : i < (u++[c]).length)]
    by_cases he : i = j
    · subst i
      simp [entry,u]
    rw [entry_left (by simp only [u,List.length_replicate]; omega : i < u.length),
      ite_eq_right he]
    exact entry_replicate a (by omega)
  have he : i = (u++[c]).length + (i-(j+1)) := by omega
  conv_lhs => rw [he,entry_right]
  rw [entry_replicate a (by omega),ite_eq_right (by omega)]

variable [NeZero m]

theorem both.horizontal (hd : north ∈ D) (he : east ∈ D)
    (hu : u.length = m) (hv : v.length = m) (h : aligned m u v) : both m D u v :=
  ⟨Up.horizontal hd he hu hv h,Up.horizontal hd he hv hu h.symm⟩

theorem both.special (hd : north ∈ D) (he : east ∈ D)
    {a b c : Glyph} (h : a.Combines b c) (j l : ℕ) (hj : j+1+l=m) :
    both m D (List.replicate j a ++ [c] ++ List.replicate l a)
      (List.replicate j 0 ++ [b] ++ List.replicate l 0) := by
  refine both.horizontal hd he (by simp; omega) (by simp; omega) ?_
  intro p _
  rcases h.1 p with ha|hb
  · left
    intro i hi
    simp only [roof,entry_special _ _ j l i (by omega)]
    split <;> simp [h.2,ha]
  right
  refine ⟨a p,0,?_⟩
  intro i hi
  simp only [roof,entry_special _ _ j l i (by omega)]
  split <;> simp [h.2,hb]

def physical (m : ℕ) [NeZero m] (hd : north ∈ D) (he : east ∈ D) : Bars m where
  act := both m D
  refl u := ⟨⟨_,Rise.refl _ _ u⟩,⟨_,Rise.refl _ _ u⟩⟩
  symm h := h.symm
  trans h k := ⟨h.1.trans k.1,k.2.trans h.2⟩
  append h k := ⟨h.1.append k.1 hd,h.2.append k.2 hd⟩
  size h := h.1.choose_spec.size
  same a b := both.horizontal hd he List.length_replicate List.length_replicate
    fun p _ => .inr ⟨a p,b p,fun i hi => by rw [roof,roof,entry_replicate _ hi,entry_replicate _ hi]; exact ⟨rfl,rfl⟩⟩
  across _ _ _ h := both.special hd he h
  periodic a b h := by
    have ha (i : ℕ) (hi : i < [a].length) (p : XY) (_ : p ∈ unit) :
        roof [a] i p ≡ roof [b] i p [ZMOD m] := by
      obtain rfl : i = 0 := by simpa using hi
      exact h p
    exact ⟨Up.periodic hd rfl ha, Up.periodic hd rfl fun i hi p hp => (ha i hi p hp).symm⟩

end RegularDissection.Bands
