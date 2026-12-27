import RegularDissection.BandLayer

/-! Neighbouring strips can be solved independently once their two
profiles have been specified. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} {D A B C E : Set XY} {l r s t : ℝ}

def splice (s : ℝ) (A B : Set XY) := {p : XY | if p.1 < s then p ∈ A else p ∈ B}

theorem agree.refl (l r : ℝ) (A : Set XY) : agree l r A A := fun _ _ => Iff.rfl
theorem agree.symm (h : agree l r A B) : agree l r B A := fun _ hp => (h _ hp).symm
theorem agree.trans (h : agree l r A B) (g : agree l r B C) : agree l r A C :=
  fun _ hp => (h _ hp).trans (g _ hp)

theorem agree.left (l s : ℝ) (A B : Set XY) : agree l s (splice s A B) A :=
  fun _ hp => by rw [splice,mem_ofPred_eq,ite_eq_left hp.2]

theorem agree.right (s r : ℝ) (A B : Set XY) : agree s r (splice s A B) B :=
  fun _ hp => by rw [splice,mem_ofPred_eq,ite_eq_right (not_lt.mpr hp.1)]

theorem Layer.join (h : Layer m D l s A B t) (g : Layer m D s r A B t)
    (hl : l ≤ s) (hr : s ≤ r) : Layer m D l r A B t := by
  have he : band l r A B t = band l s A B t ∪ band s r A B t := by
    ext p
    constructor
    · rintro ⟨⟨hx,hy⟩,hp⟩
      rcases lt_or_ge p.1 s with hs|hs
      · exact .inl ⟨⟨hx,hs⟩,hp⟩
      exact .inr ⟨⟨hs,hy⟩,hp⟩
    · rintro (⟨⟨hx,hy⟩,hp⟩|⟨⟨hx,hy⟩,hp⟩)
      · exact ⟨⟨hx,hy.trans_le hr⟩,hp⟩
      exact ⟨⟨hl.trans hx,hy⟩,hp⟩
  constructor
  · rintro p ⟨hx,hy⟩
    rcases lt_or_ge p.1 s with hs|hs
    · exact h.inside p ⟨hx,hs⟩
    exact g.inside p ⟨hs,hy⟩
  rw [he]
  exact h.paved.union g.paved (disjoint_left.mpr fun _ hx hy => (not_le.mpr hx.1.2) hy.1.1)

theorem Reach.join (h : Reach m D l s A B) (g : Reach m D s r A B)
    (hl : l ≤ s) (hr : s ≤ r) : Reach m D l r A B := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨max a b,fun n hn => (ha n ((le_max_left _ _).trans hn)).join
    (hb n ((le_max_right _ _).trans hn)) hl hr⟩

theorem Reach.paste (h : Reach m D l s A B) (g : Reach m D s r C E)
    (hl : l ≤ s) (hr : s ≤ r) : Reach m D l r (splice s A C) (splice s B E) :=
  (h.congr (agree.left _ _ _ _).symm (agree.left _ _ _ _).symm).join
    (g.congr (agree.right _ _ _ _).symm (agree.right _ _ _ _).symm) hl hr

theorem Reach.cut (h : Reach m D l s A B) (g : Reach m D s r A C)
    (hl : l ≤ s) (hr : s ≤ r) : Reach m D l r A (splice s B C) :=
  (h.congr (agree.refl _ _ _) (agree.left _ _ _ _).symm).join
    (g.congr (agree.refl _ _ _) (agree.right _ _ _ _).symm) hl hr

theorem Reach.done (h : Reach m D l s A C) (g : Reach m D s r B C)
    (hl : l ≤ s) (hr : s ≤ r) : Reach m D l r (splice s A B) C :=
  (h.congr (agree.left _ _ _ _).symm (agree.refl _ _ _)).join
    (g.congr (agree.right _ _ _ _).symm (agree.refl _ _ _)) hl hr

end RegularDissection.Bands
