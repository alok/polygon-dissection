import RegularDissection.BandWrap

/-! Add contributions by cutting only the unit square. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {S T : Set XY}

def localize (a : Glyph) (S : Set XY) := if h : Shape S then a.cut h else 0

theorem localize_val (a : Glyph) (hs : Shape S) (p : XY) :
    localize a S p = if p ∈ S then a p else 0 := by rw [localize,dite_eq_left hs]; rfl

@[simp] theorem localize_empty (a : Glyph) : localize a ∅ = 0 := by
  apply Glyph.ext; funext p; simp only [localize_val a Shape.empty]; simp

@[simp] theorem localize_unit (a : Glyph) : localize a unit = a := by
  apply Glyph.ext; funext p
  rw [localize_val a unit_shape]
  split
  · rfl
  exact (a.out p (by assumption)).symm

theorem localize_atom {a : Glyph} (hs : Shape S) (hu : S ⊆ unit)
    {j : ℤ} (he : ∀ p ∈ S, a p = j) : localize a S = Glyph.atom S hs hu j := by
  apply Glyph.ext; funext p
  rw [localize_val _ hs,Glyph.atom_val]
  split
  · exact he p (by assumption)
  rfl

theorem localize_union (a : Glyph) (hs : Shape S) (ht : Shape T) (hd : Disjoint S T) :
    (localize a S).Combines (localize a T) (localize a (S ∪ T)) := by
  constructor <;> intro p
  all_goals
    simp only [localize_val _ hs,localize_val _ ht,localize_val _ (hs.union ht),mem_union]
    by_cases hp : p ∈ S
    · simp [hp,disjoint_left.mp hd hp]
    simp [hp]

namespace System
variable (R : System m)

def piece (v : XY) (i : ℕ) (a : Glyph) (S : Set XY) : R.Charge :=
  R.value i (localize a (wrap v '' S))

@[simp] theorem piece_empty (v : XY) (i : ℕ) (a : Glyph) : R.piece v i a ∅ = 0 := by simp [piece]
@[simp] theorem piece_unit (v : XY) (i : ℕ) (a : Glyph) : R.piece v i a unit = R.value i a := by
  simp [piece,wrap_all]

theorem piece_add (v : XY) (i : ℕ) (a : Glyph) (hu : S ∪ T ⊆ unit)
    (hs : Shape S) (ht : Shape T) (hd : Disjoint S T) :
    R.piece v i a (S ∪ T) = R.piece v i a S + R.piece v i a T := by
  have hsu := subset_union_left.trans hu
  have htu := subset_union_right.trans hu
  unfold piece
  rw [image_union]
  apply R.embed_injective
  exact R.slot_split (localize_union a (wrap_shape v hs hsu) (wrap_shape v ht htu)
    (wrap_disjoint v hsu htu hd)) _

end System
end RegularDissection.Bands
