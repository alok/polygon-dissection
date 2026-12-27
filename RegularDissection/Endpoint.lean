import RegularDissection.Subgroup

/-! All copies hitting a changed source see one of the two endpoint counts. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)
  {E F : Set Plane} {x : Node b} {t : Label a}

def Falls (E F : Set Plane) (x : Plane) := ∃ k : ℕ, D.count E x = D.count F x + 2*k

theorem other (x : Node b) (t : Label a) :
    ∃ u, D.source (D.neighbor x t) u = D.source x t ∧
      (u.1 = u.2.2 ↔ ¬ t.1 = t.2.2) := by
  rcases t with ⟨_|_,i,e⟩
  · refine ⟨(true,nextIndex a x.2 (i,e)),D.same_source _ _,?_⟩
    change true = e ↔ ¬ false = e
    cases e <;> decide
  refine ⟨(false,previous a x.2 (i,e)),(D.before _ _).symm,?_⟩
  change false = e ↔ ¬ true = e
  cases e <;> decide

theorem count_transport (E : Set Plane) (p : Plane) (t u : Label a)
    (h : (t.1 = t.2.2) ↔ u.1 = u.2.2) :
    D.count E ((D.slot u).symm (D.slot t p)) = D.count E p := by
  have e := D.count_back E t (D.slot t p)
  rw [IsometryEquiv.symm_apply_apply] at e
  simp only [D.count_back,← h]
  exact e.symm

theorem ends_fall {p : Plane} (h : D.Falls E F (base a x p))
    (h' : D.Falls E F (base a (D.neighbor x t) p)) (j : Label a) :
    D.Falls E F ((D.slot j).symm (D.source x t p)) := by
  have lift {y : Node b} {i : Label a} (hs : D.source y i = D.source x t)
      (he : (i.1 = i.2.2) ↔ j.1 = j.2.2) (hf : D.Falls E F (base a y p)) :
      D.Falls E F ((D.slot j).symm (D.source x t p)) := by
    rw [← hs,source_apply,Falls,D.count_transport E _ _ _ he,D.count_transport F _ _ _ he]
    exact hf
  by_cases he : (t.1 = t.2.2) ↔ j.1 = j.2.2
  · exact lift rfl he h
  obtain ⟨u,hu,hu'⟩ := D.other x t
  exact lift hu (hu'.trans (by tauto)) h'

end RegularDissection.Blocks.Steps
