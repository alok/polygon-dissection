import RegularDissection.BandCentral

/-! Finite affine tests in arbitrary oblique coordinates. This definition
lets us use the same bookkeeping throughout a change of coordinates. -/
noncomputable section
open Set OddFour
open scoped Classical
namespace RegularDissection.Bands

abbrev XY := ℝ × ℝ

def Shape (S : Set XY) : Prop :=
  ∀ f g : ℂ → ℝ, Form f → Form g → Rule (fun z => (f z,g z) ∈ S)

def Aff (p : XY → ℝ) : Prop :=
  ∀ f g : ℂ → ℝ, Form f → Form g → Form (fun z => p (f z,g z))

namespace Aff
variable {p q : XY → ℝ}

theorem x : Aff Prod.fst := fun _ _ h _ => h
theorem y : Aff Prod.snd := fun _ _ _ h => h
theorem const (r : ℝ) : Aff (fun _ => r) := fun _ _ _ _ => Form.const r

theorem add (hp : Aff p) (hq : Aff q) : Aff (fun t => p t + q t) :=
  fun f g hf hg => (hp f g hf hg).add (hq f g hf hg)

theorem sub (hp : Aff p) (hq : Aff q) : Aff (fun t => p t - q t) :=
  fun f g hf hg => (hp f g hf hg).sub (hq f g hf hg)

theorem scale (a : ℝ) (hp : Aff p) : Aff (fun t => a * p t) :=
  fun f g hf hg => (hp f g hf hg).scale a

theorem le (hp : Aff p) (hq : Aff q) : Shape {t | p t ≤ q t} :=
  fun f g hf hg => Rule.le (hp f g hf hg) (hq f g hf hg)

theorem lt (hp : Aff p) (hq : Aff q) : Shape {t | p t < q t} :=
  fun f g hf hg => (Rule.lt ((hq f g hf hg).sub (hp f g hf hg))).congr
    fun _ => sub_pos

end Aff

namespace Shape
variable {S T : Set XY}

theorem empty : Shape ∅ := fun _ _ _ _ => Rule.const False
theorem univ : Shape univ := fun _ _ _ _ => Rule.const True

theorem union (hs : Shape S) (ht : Shape T) : Shape (S ∪ T) :=
  fun f g hf hg => (hs f g hf hg).either (ht f g hf hg)

theorem inter (hs : Shape S) (ht : Shape T) : Shape (S ∩ T) :=
  fun f g hf hg => (hs f g hf hg).both (ht f g hf hg)

theorem compl (hs : Shape S) : Shape Sᶜ :=
  fun f g hf hg => (hs f g hf hg).neg

theorem diff (hs : Shape S) (ht : Shape T) : Shape (S \ T) := hs.inter ht.compl

theorem finite_union {ι : Type*} {U : ι → Set XY} {s : Finset ι} (h : ∀ i ∈ s, Shape (U i)) :
    Shape (⋃ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty => simp; exact empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h _ (Finset.mem_insert_self _ _)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem comp {p q : XY → ℝ} (hs : Shape S) (hp : Aff p) (hq : Aff q) :
    Shape {t | (p t,q t) ∈ S} :=
  fun f g hf hg => hs _ _ (hp f g hf hg) (hq f g hf hg)

theorem pull (hs : Shape S) (v : XY) : Shape {t | t + v ∈ S} :=
  hs.comp (Aff.x.add (.const v.1)) (Aff.y.add (.const v.2))

theorem push (hs : Shape S) (v : XY) : Shape ((·+v) '' S) := by
  have he : (·+v) '' S = {t | t + (-v) ∈ S} := by
    ext t
    constructor
    · rintro ⟨p,hp,rfl⟩; simpa using hp
    intro h
    exact ⟨_,h,neg_add_cancel_right _ _⟩
  rw [he]; exact hs.pull _

end Shape

def unit : Set XY := {p | (0 ≤ p.1 ∧ p.1 < 1) ∧ (0 ≤ p.2 ∧ p.2 < 1)}

theorem unit_shape : Shape unit :=
  (((Aff.const 0).le Aff.x).inter (Aff.x.lt (Aff.const 1))).inter
    (((Aff.const 0).le Aff.y).inter (Aff.y.lt (Aff.const 1)))

def vec (i j : ℤ) : XY := (i,j)

end RegularDissection.Bands
