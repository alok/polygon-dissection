import RegularDissection.BandPartition

/-! Finite sums of letters give simultaneous assignments to disjoint
subsets of a column. -/
noncomputable section
open Set
open scoped Classical
namespace RegularDissection.Bands.Glyph

theorem exists_add (a b : Glyph) : ∃ c : Glyph, ∀ p, c p = a p + b p := by
  let f := fun p => a p + b p
  have hf : (range f).Finite := by
    apply ((a.finite.prod b.finite).image (fun z => z.1+z.2)).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨(a p,b p),⟨⟨p,rfl⟩,⟨p,rfl⟩⟩,rfl⟩
  have ht (j : ℤ) : Shape {p | f p = j} := by
    have he : {p | f p = j} =
        ⋃ i ∈ a.finite.toFinset, {p | a p = i} ∩ {p | b p = j-i} := by
      ext p
      simp [f]; omega
    rw [he]
    exact Shape.finite_union fun i _ => (a.test i).inter (b.test _)
  exact ⟨⟨f,hf,ht,fun p hp => by simp [f,a.out _ hp,b.out _ hp]⟩,fun p => rfl⟩

instance : Add Glyph := ⟨fun a b => (exists_add a b).choose⟩

@[simp] theorem add_val (a b : Glyph) (p : XY) : (a+b) p = a p + b p :=
  (exists_add a b).choose_spec p

theorem val_injective : Function.Injective val := fun _ _ h => Glyph.ext h

instance : AddCommMonoid Glyph where
  add_assoc a b c := by apply Glyph.ext; funext; simp [add_assoc]
  zero_add a := by apply Glyph.ext; funext; simp
  add_zero a := by apply Glyph.ext; funext; simp
  add_comm a b := by apply Glyph.ext; funext; simp [add_comm]
  nsmul := nsmulRec

theorem sum_val {ι : Type*} (s : Finset ι) (a : ι → Glyph) (p : XY) :
    (∑ i ∈ s, a i) p = ∑ i ∈ s, a i p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,add_val,ih]

theorem Apart.symm {a b : Glyph} (h : Apart a b) : Apart b a := fun p => (h p).symm

theorem Apart.sum {ι : Type*} {s : Finset ι} {f : ι → Glyph} {a : Glyph}
    (h : ∀ i ∈ s, Apart a (f i)) : Apart a (∑ i ∈ s, f i) := by
  intro p
  by_cases hp : a p = 0
  · exact .inl hp
  right
  rw [sum_val]
  exact Finset.sum_eq_zero fun i hi => (h i hi p).resolve_left hp

theorem atom_apart {S T : Set XY} {hs : Shape S} {hu : S ⊆ unit}
    {ht : Shape T} {hv : T ⊆ unit} {i j : ℤ} (h : Disjoint S T) :
    Apart (atom S hs hu i) (atom T ht hv j) := by
  intro p
  by_cases hp : p ∈ S
  · exact .inr (by simp [disjoint_left.mp h hp])
  exact .inl (by simp [hp])

end RegularDissection.Bands.Glyph
