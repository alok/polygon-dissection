import RegularDissection.BandRelations

/-! The normalized contributions of all letters commute in the original
group. This does not identify a word with its abelianization. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {v : XY}

structure FreeStep (R : Bars m) (v : XY) : Prop where
  pos : 0 < v.1
  moves : R.accepts v
  apart : ∀ k : ℕ, 0 < k → k < m → ∀ i : ℤ, (k • v).1 ≠ i

namespace Bars
variable (R : Bars m)

theorem slot_split {a b c : Glyph} (h : a.Combines b c) (i : ℕ) :
    R.slot i c = R.slot i a * R.slot i b := by
  simp only [Moves.slot,R.base_split h,mul_assoc,inv_mul_cancel_left]

theorem small (hv : FreeStep R v) {S : Set XY} (hs : Shape S) (hu : S ⊆ unit)
    (hn : Narrow v.1 S) (ha : Scatter m v S) (z : ℤ) (g : Glyph) (j : ℕ) :
    Commute (R.base (Glyph.atom S hs hu z)) (R.slot j g) := by
  rcases S.eq_empty_or_nonempty with he|hne
  · subst S
    have he : Glyph.atom ∅ hs hu z = 0 := by apply Glyph.ext; funext; simp [Glyph.atom]
    rw [he,Moves.base_zero]; exact Commute.one_left _
  obtain ⟨T,rfl⟩ := make_track hv.pos hs hu hne hn (fun k : Fin m => (ha k k.isLt).1)
  have hd (k : Fin m) (hk : k ≠ 0) : Disjoint T.patch (T.area k) := by
    apply disjoint_left.mpr
    rintro p hp ⟨q,hq,hqp⟩
    have hr := (ha k k.isLt).2 (Nat.pos_of_ne_zero fun he => hk (Fin.ext (by simpa using he)))
    apply hr q hq p hp (T.col k)
    have he := congrArg Prod.fst hqp
    simp only [Prod.fst_add,Prod.fst_sub,vec] at he
    linarith
  rw [R.slot_split (g.split hs)]
  refine (R.atom_transfer hv.moves T hd z (fun p hp => by simp [Glyph.cut,hp]) j).mul_right ?_
  apply R.separate
  intro p
  by_cases hp : p ∈ T.patch <;> simp [Glyph.atom,Glyph.cut,hp]

theorem all (hv : FreeStep R v) (a g : Glyph) (j : ℕ) :
    Commute (R.base a) (R.slot j g) := by
  let P := fun S : Set XY => (∃ z, ∀ p ∈ S, a p = z) ∧ Narrow v.1 S ∧ Scatter m v S
  have hp : Cut P unit := by
    apply (Cut.narrow unit_shape (Subset.refl _) hv.pos).refine
    intro U hu hU hn
    apply (Cut.scatter hU hu hv.apart).refine
    intro V hv' hV hc
    apply (Cut.glyph a hV).refine
    intro W hw hW hz
    have ht := hw.trans hv'
    exact .leaf hW ⟨hz,fun p hq q hr => hn p (ht hq) q (ht hr),
      fun k hk => ⟨(hc k hk).1.sub hw,fun h => ((hc k hk).2 h).sub hw⟩⟩
  let Q := fun S : Set XY => ∀ hs : Shape S, Commute (R.base (a.cut hs)) (R.slot j g)
  have hq : Q unit := by
    apply hp.elim
    · intro hs
      have he : a.cut hs = 0 := by apply Glyph.ext; funext; simp [Glyph.cut]
      rw [he,Moves.base_zero]; exact Commute.one_left _
    · intro U V _ hU hV hd ih ih' hs
      have hc : (a.cut hU).Combines (a.cut hV) (a.cut hs) := by
        constructor <;> intro p
        all_goals
          by_cases hx : p ∈ U
          · simp [Glyph.cut,hx,disjoint_left.mp hd hx]
          by_cases hy : p ∈ V
          · simp [Glyph.cut,hx,hy,show p ∈ U ∪ V from Or.inr hy]
          simp [Glyph.cut,hx,hy,show p ∉ U ∪ V from not_or.mpr ⟨hx,hy⟩]
      rw [R.base_split hc]
      exact (ih hU).mul_left (ih' hV)
    rintro S hu hs ⟨⟨z,hz⟩,hn,ha⟩ hS
    have he : a.cut hS = Glyph.atom S hs hu z := by
      apply Glyph.ext; funext p
      by_cases h : p ∈ S
      · simp [Glyph.atom,Glyph.cut,h,hz p h]
      simp [Glyph.atom,Glyph.cut,h]
    rw [he]
    exact R.small hv hs hu hn ha z g j
  have he : a.cut unit_shape = a := by
    apply Glyph.ext; funext p
    by_cases h : p ∈ unit
    · simp [Glyph.cut,h]
    simp [Glyph.cut,h,a.out p h]
  exact he ▸ hq unit_shape

theorem commute (hv : FreeStep R v) (a g : Glyph) (i j : ℕ) :
    Commute (R.slot i a) (R.slot j g) := Moves.commute_all (R.all hv a g) i j

end Bars
end RegularDissection.Bands
