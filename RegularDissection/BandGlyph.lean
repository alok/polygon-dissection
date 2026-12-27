import RegularDissection.BandShape

/-! One letter records the next free integer level for each point in
the half-open unit square. Outside the square it is extended by zero. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands

@[ext] structure Glyph where
  val : XY → ℤ
  finite : (range val).Finite
  test : ∀ j, Shape {p | val p = j}
  out : ∀ p, p ∉ unit → val p = 0

namespace Glyph
instance : CoeFun Glyph (fun _ => XY → ℤ) := ⟨val⟩

instance : Zero Glyph where
  zero := ⟨fun _ => 0,by simp,fun j _ _ _ _ => OddFour.Rule.const (0 = j),
    fun _ _ => rfl⟩

@[simp] theorem zero_val (p : XY) : (0 : Glyph) p = 0 := rfl

theorem atom_rule {S : Set XY} (hs : Shape S) (i j : ℤ) :
    Shape {p | (if p ∈ S then i else 0) = j} := by
  have he : {p | (if p ∈ S then i else 0) = j} =
      (if i = j then S else ∅) ∪ (if 0 = j then Sᶜ else ∅) := by
    ext p
    by_cases h : p ∈ S <;> by_cases hi : i = j <;> by_cases hj : 0 = j <;> simp [*]
  rw [he]
  apply Shape.union <;> split <;> first | exact hs | exact hs.compl | exact Shape.empty

def atom (S : Set XY) (hs : Shape S) (hu : S ⊆ unit) (i : ℤ) : Glyph where
  val p := if p ∈ S then i else 0
  finite := by
    apply ((finite_singleton (0:ℤ)).insert i).subset
    rintro _ ⟨p,rfl⟩; dsimp only; split <;> simp
  test := atom_rule hs i
  out p hp := ite_eq_right fun h => hp (hu h)

@[simp] theorem atom_val (S : Set XY) (hs : Shape S) (hu : S ⊆ unit) (i : ℤ) (p : XY) :
    atom S hs hu i p = if p ∈ S then i else 0 := rfl

@[simp] theorem atom_zero (S : Set XY) (hs : Shape S) (hu : S ⊆ unit) : atom S hs hu 0 = 0 := by
  apply Glyph.ext; funext; simp

def cut (a : Glyph) {S : Set XY} (hs : Shape S) : Glyph where
  val p := if p ∈ S then a p else 0
  finite := by
    apply (a.finite.insert 0).subset
    rintro _ ⟨p,rfl⟩; dsimp only; split
    · exact mem_insert_of_mem _ ⟨p,rfl⟩
    simp
  test j := by
    have he : {p | (if p ∈ S then a p else 0) = j} =
        (S ∩ {p | a p = j}) ∪ (if 0 = j then Sᶜ else ∅) := by
      ext p
      by_cases h : p ∈ S <;> by_cases hj : 0 = j <;> simp [*]
    rw [he]
    apply Shape.union (hs.inter (a.test j))
    split
    · exact hs.compl
    exact Shape.empty
  out p hp := by simp [a.out p hp]

@[simp] theorem cut_val (a : Glyph) {S : Set XY} (hs : Shape S) (p : XY) :
    a.cut hs p = if p ∈ S then a p else 0 := rfl

def Apart (a b : Glyph) : Prop := ∀ p, a p = 0 ∨ b p = 0
def Combines (a b c : Glyph) : Prop := Apart a b ∧ ∀ p, c p = a p + b p

theorem split (a : Glyph) {S : Set XY} (hs : Shape S) :
    Combines (a.cut hs) (a.cut hs.compl) a := by
  constructor <;> intro p <;> by_cases h : p ∈ S <;> simp [h]

theorem test_all (a : Glyph) (P : ℤ → Prop) : Shape {x | P (a x)} := by
  let t := a.finite.toFinset.filter P
  have he : {x | P (a x)} = ⋃ j ∈ t, {x | a x = j} := by
    ext p
    simp [t]
  rw [he]
  exact Shape.finite_union fun j _ => a.test j

end Glyph
end RegularDissection.Bands
