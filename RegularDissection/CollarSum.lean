import RegularDissection.ChartEnds

/-! Positive support recovers the original prototype. Only the sum outside
the protected inner region has to be zero or one. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b)

theorem mass_eval (w : Weight) (x : Plane) :
    D.mass w x = ∑ t, w (D.slot t x) := by
  symm
  change _ = copies a b (D.ends w) x
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_prod_type,
    Fintype.sum_prod_type,← Finset.sum_add_distrib,copies]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,Fintype.sum_bool]
  simp only [true_out,true_in,false_out,false_in,ends]
  ac_rfl

theorem support_count {w : Weight} {x : Plane} (h : D.mass w x ≤ 1) :
    D.count {y | 0 < w y} x = D.mass w x := by
  rw [count_copies]
  change D.mass _ _ = _
  rw [mass_eval,mass_eval]
  rw [mass_eval] at h
  apply Finset.sum_congr rfl
  intro t ht
  have he : w (D.slot t x) ≤ 1 :=
    (Finset.single_le_sum (f := fun j => w (D.slot j x)) (fun _ _ => Nat.zero_le _) ht).trans h
  rw [mark_apply,mem_ofPred_eq]
  split <;> omega

variable {ι : Type} [Fintype ι] {s : ℝ} {U : Set Plane}

theorem collar_sum (E : ι → Set Plane) (hr : ∀ i, PlaneRule (· ∈ E i))
    (h₁ : ∀ i, E i ⊆ enlarged (a*b) s) (h₂ : ∀ i, D.G '' E i ⊆ enlarged (a*b) s)
    (he : ∀ᶠ x in residual Plane, x ∉ U →
      (∑ i, D.mass (mark (E i))) x = mark (enlarged (a*b) s) x) :
    ∃ P, D.Collar s U P := by
  let w := ∑ i, mark (E i)
  let P := {y | 0 < w y}
  have hp (x : Plane) : x ∈ P ↔ ∃ i, x ∈ E i := by
    simp [P,w,Finset.sum_apply,Finset.Nonempty]
  refine ⟨P,(PlaneRule.some hr).congr fun x => (hp x).symm,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (hp x).mp hx
    exact h₁ i hi
  · intro x hx
    obtain ⟨i,hi⟩ := (hp x).mp hx
    exact h₂ i ⟨x,hi,rfl⟩
  filter_upwards [he] with x hx hu
  have hw : D.mass w x = mark (enlarged (a*b) s) x := by
    unfold w; rw [map_sum]
    exact hx hu
  exact (D.support_count (hw.le.trans (mark_le_one _ _))).trans hw

end RegularDissection.Blocks.Steps
