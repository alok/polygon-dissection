import RegularDissection.BandRead

/-! Translation of patches modulo the integer grid. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {S T : Set XY} {m : ℕ} [NeZero m] {v : XY}

def wrap (v p : XY) : XY := (Int.fract (p.1+v.1),Int.fract (p.2+v.2))

theorem wrap_mem (v p : XY) : wrap v p ∈ unit :=
  ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem wrap_back (v : XY) {p : XY} (hp : p ∈ unit) : wrap (-v) (wrap v p) = p := by
  have he (a b : ℝ) (ha : 0 ≤ a ∧ a < 1) : Int.fract (Int.fract (a+b) + -b) = a := by
    rw [show Int.fract (a+b) + -b = a-⌊a+b⌋ by rw [Int.fract]; ring,
      Int.fract_sub_intCast,Int.fract_eq_self.mpr ha]
  exact Prod.ext (he _ _ hp.1) (he _ _ hp.2)

theorem wrap_all (v : XY) : wrap v '' unit = unit := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,_,rfl⟩; exact wrap_mem _ _
  exact fun _ hp => ⟨_,wrap_mem _ _,by simpa only [neg_neg] using wrap_back (-v) hp⟩

theorem wrap_disjoint (v : XY) (hs : S ⊆ unit) (ht : T ⊆ unit) (hd : Disjoint S T) :
    Disjoint (wrap v '' S) (wrap v '' T) := by
  apply disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
  apply disjoint_left.mp hd ha
  rwa [← wrap_back v (hs ha),← he,wrap_back v (ht hb)]

theorem wrap_eq {i j : ℤ} {p : XY} (hp : p+v-vec i j ∈ unit) :
    wrap v p = p+(v-vec i j) := by
  rw [← add_sub_assoc]
  have he (a : ℝ) (b : ℤ) (h : 0 ≤ a-b ∧ a-b < 1) : Int.fract a = a-b := by
    rw [← Int.fract_sub_intCast a b,Int.fract_eq_self.mpr h]
  exact Prod.ext (he _ i hp.1) (he _ j hp.2)

theorem wrap_residue {i j : ℤ} (h : ∀ p ∈ S, p+v-vec i j ∈ unit) :
    wrap v '' S = residue v i j S :=
  Set.image_congr fun _ hp => wrap_eq (h _ hp)

theorem wrap_shape (v : XY) (hs : Shape S) (hu : S ⊆ unit) : Shape (wrap v '' S) := by
  induction Cut.place hs hu v with
  | empty => rw [image_empty]; exact .empty
  | leaf h h' =>
    obtain ⟨i,j,he⟩ := h'
    rw [wrap_residue he]
    exact h.push _
  | union h h' _ ih ih' =>
    rw [image_union]
    exact (ih h.shape (subset_union_left.trans hu)).union
      (ih' h'.shape (subset_union_right.trans hu))

theorem Track.area_wrap (T : Track m v) (k : Fin m) : T.area k = wrap (k.val • v) '' T.patch := by
  apply Eq.symm
  apply wrap_residue
  intro p hp
  apply T.inside k
  exact ⟨p,hp,add_sub_assoc _ _ _ |>.symm⟩

end RegularDissection.Bands
