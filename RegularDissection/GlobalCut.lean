import RegularDissection.TwoColours

/-! A cut with at most the degree many crossing edges cannot have a
nontrivial colour class on both sides of a crossing edge. -/

open Set SimpleGraph OddFour.Copies
open scoped Classical

namespace RegularDissection.Matching
variable {V : Type*} {X : SimpleGraph V} {U W : Set V}

/-- The finite cut condition, before choosing a uniform neighbourhood. -/
def GlobalCut (X : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ U : Set V, (exits X U univ).Finite → (exits X U univ).ncard ≤ d →
    ∀ x y, x ∈ U → y ∉ U → X.Adj x y →
    (∃ z ∈ U, X.Adj x z) → (∃ z ∉ U, X.Adj y z) → False

private theorem switch_colour (h : (exits X U univ).Finite)
    (hw : ∀ x y, X.Adj x y → (x ∈ W ↔ y ∈ W)) :
    (exits X {x | ¬(x ∈ U ↔ x ∈ W)} univ).ncard ≤ (exits X U univ).ncard := by
  let D := {x | ¬(x ∈ U ↔ x ∈ W)}
  let f (e : V × V) := if e.1 ∈ U then e else e.swap
  have into (e : V × V) (he : e ∈ exits X D univ) : f e ∈ exits X U univ := by
    rcases e with ⟨x,y⟩
    obtain ⟨hx,ha,hy,_⟩ := he
    have hw' := hw _ _ ha
    change ¬(x ∈ U ↔ x ∈ W) at hx
    change ¬¬(y ∈ U ↔ y ∈ W) at hy
    unfold f
    split
    · exact ⟨by assumption,ha,by tauto,mem_univ _⟩
    exact ⟨by tauto,ha.symm,by assumption,mem_univ _⟩
  let g (e : V × V) := if e.1 ∈ D then e else e.swap
  have inv : LeftInvOn g f (exits X D univ) := by
    intro e he
    by_cases ha : e.1 ∈ U
    · simp [g,f,ha,he.1]
    simp [g,f,ha,he.2.2.1]
  exact ncard_le_ncard_of_injOn f into inv.injOn h

namespace Layers
variable {b : ℕ} [NeZero b] {A ι : Type*} [AddCommGroup A] [IsAddTorsionFree A]
  [Fintype ι] (L : Layers A ι b)

theorem global_cut (hq : 3 ≤ Fintype.card ι) (hd : L.TwoDirections) :
    GlobalCut L.graph (2 * Fintype.card ι) := by
  intro U hf hc x y hx hy hxy
  rintro ⟨z,hz,hxz⟩ ⟨t,ht,hyt⟩
  obtain ⟨W,hw,hfin⟩ := L.finite_defect hf hd
  let D := {x | ¬(x ∈ U ↔ x ∈ W)}
  have h₁ := (switch_colour hf hw).trans hc
  rw [(L.boundary_count hfin).2] at h₁
  have hs : D.Subsingleton := L.small_cut hq hfin (Nat.le_of_mul_le_mul_left h₁ (by decide))
  have hw₁ := hw _ _ hxy
  have hw₂ := hw _ _ hxz
  have hw₃ := hw _ _ hyt
  by_cases hxw : x ∈ W
  · exact hyt.ne (hs (show y ∈ D from fun h => hy (h.mpr (hw₁.mp hxw)))
      (show t ∈ D from fun h => ht (h.mpr (hw₃.mp (hw₁.mp hxw)))))
  exact hxz.ne (hs (show x ∈ D from fun h => hxw (h.mp hx))
    (show z ∈ D from fun h => hxw (hw₂.mpr (h.mp hz))))

end Layers
end RegularDissection.Matching
