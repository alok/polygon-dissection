import RegularDissection.ArrowLink

/-! One arrow contributes exactly the two indicated chart weights. -/
noncomputable section
open Pentagon Set
namespace RegularDissection.Blocks.Steps
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {j k : Fin b}
  {g : Motion} {s : ℝ} {E P : Set Plane}

theorem Placed.projected (h : Placed a j P E) :
    project a b (mark E) = chart a j (mark P) := by
  obtain ⟨i,rfl⟩ := h
  rw [project_branch,project_turn]

theorem Placed.inside (h : Placed a j P E) (hn : 3 ≤ a*b) (hs : 0 < s)
    (hp : P ⊆ K (a*b) s) : E ⊆ enlarged (a*b) s := by
  obtain ⟨⟨i,t⟩,rfl⟩ := h
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hi := spin_enlarged (-high b i) (spin_enlarged (low a j) (K_subset hn hs (hp hx)))
  cases t
  · exact hi
  exact reflect_region.mpr hi

def mass (D : Steps a b) : Weight →+ Weight where
  toFun w := project a b (D.ends w)
  map_zero' := by
    have e : D.ends (0 : Weight) = 0 := by funext x; simp [ends]
    rw [e,map_zero]
  map_add' u w := by
    have e : D.ends (u+w) = D.ends u + D.ends w := by
      funext x
      simp only [ends,Pi.add_apply]
      exact add_add_add_comm _ _ _ _
    rw [e,map_add]

theorem mass_mark (D : Steps a b) (P : Set Plane) :
    D.mass (mark P) = project a b (mark P) + project a b (mark (D.G '' P)) := by
  have h : D.ends (mark P) = mark P + mark (D.G '' P) := by
    funext x
    rw [ends,Pi.add_apply,mark_image]
  change project a b (D.ends (mark P)) = _
  rw [h,map_add]

theorem Link.realize (hl : D.Link j k g) (hn : 3 ≤ a*b) (hs : 0 < s)
    (hp : P ⊆ K (a*b) s) (hq : g '' P ⊆ K (a*b) s) (hr : PlaneRule (· ∈ P)) :
    ∃ E, PlaneRule (· ∈ E) ∧ E ⊆ enlarged (a*b) s ∧ D.G '' E ⊆ enlarged (a*b) s ∧
      D.mass (mark E) = chart a j (mark P) + chart a k (mark (g '' P)) := by
  obtain ⟨h,h₁|h₂⟩ := hl P
  · refine ⟨_,rule_image hr h,h₁.1.inside hn hs hp,h₁.2.inside hn hs hq,?_⟩
    rw [mass_mark,h₁.1.projected,h₁.2.projected]
  refine ⟨_,rule_image hr h,h₂.2.inside hn hs hq,h₂.1.inside hn hs hp,?_⟩
  rw [mass_mark,h₂.2.projected,h₂.1.projected,add_comm]

end RegularDissection.Blocks.Steps
