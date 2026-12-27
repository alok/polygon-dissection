import RegularDissection.BandCommute

/-! Write the commutative subgroup additively. Its elements still lie
in the group of realizable words. In particular, equal sums recover
actual moves, not merely a necessary condition. -/
noncomputable section
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m]

structure System (m : ℕ) [NeZero m] extends Bars m where
  step : XY
  free : FreeStep toBars step

namespace System
variable (R : System m)

def charges : Subgroup R.Words where
  carrier := {x | ∀ y, (∀ i a, Commute (R.slot i a) y) → Commute x y}
  one_mem' := fun _ _ => Commute.one_left _
  inv_mem' := fun h y hy => (h y hy).inv_left
  mul_mem' := fun hx hz y hy => (hx y hy).mul_left (hz y hy)

theorem slot_mem (i : ℕ) (a : Glyph) : R.slot i a ∈ R.charges := fun _ h => h i a

instance : CommGroup R.charges where
  mul_comm x y := by
    apply Subtype.ext
    exact (x.property y.val fun i a => (y.property _ fun j c =>
      R.commute R.free c a j i).symm).eq

abbrev Charge := Additive R.charges

def value (i : ℕ) (a : Glyph) : R.Charge :=
  Additive.ofMul ⟨R.slot i a,R.slot_mem i a⟩

def embed (x : R.Charge) : R.Words := x.toMul.val

theorem embed_injective : Function.Injective R.embed :=
  fun _ _ h => Additive.toMul.injective (Subtype.ext h)

@[simp] theorem embed_zero : R.embed 0 = 1 := rfl
@[simp] theorem embed_add (x y : R.Charge) : R.embed (x+y) = R.embed x * R.embed y := rfl
@[simp] theorem embed_value (i : ℕ) (a : Glyph) : R.embed (R.value i a) = R.slot i a := rfl

@[simp] theorem value_zero (i : ℕ) : R.value i 0 = 0 := R.embed_injective (R.slot_zero i)

theorem value_period (i : ℕ) (a : Glyph) : R.value (i+m) a = R.value i a :=
  R.embed_injective (R.period i a)

theorem value_add (i : ℕ) {a b : Glyph} (h : a.Apart b) :
    R.value i (a+b) = R.value i a + R.value i b :=
  R.embed_injective (R.slot_split ⟨h,Glyph.add_val _ _⟩ i)

theorem value_sum {ι : Type*} {f : ι → Glyph}
    (h : Pairwise fun i j => (f i).Apart (f j)) (i : ℕ) (s : Finset ι) :
    R.value i (∑ j ∈ s,f j) = ∑ j ∈ s,R.value i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      R.value_add i (Glyph.Apart.sum fun b hb => h (by rintro rfl; contradiction)),ih]

theorem value_mod {a b : Glyph} (he : ∀ p, a p ≡ b p [ZMOD m]) (i : ℕ) :
    R.value i a = R.value i b := by
  have h : R.letter a = R.letter b := R.acts (R.periodic a b he)
  apply R.embed_injective
  rw [embed_value,embed_value,Moves.slot,Moves.slot,Moves.base,Moves.base,h]

end System
end RegularDissection.Bands
