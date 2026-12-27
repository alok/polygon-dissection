import RegularDissection.CollarSum

/-! A partial injection on the rim, with bounded descent, suffices. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Blocks.Steps
open Wedge
variable {a b : ℕ} [NeZero a] [NeZero b] {ι : Type} [Fintype ι] {s l : ℝ}
  {D : Steps a b} {A : Arrows b ι}

structure Rim (D : Steps a b) (s l : ℝ) (A : Arrows b ι) : Prop where
  link : ∀ i, D.Link (A.start i) (A.stop i) (A.send i)
  single : A.Single
  inj : A.DisjointImages
  source : ∀ i, A.cell i ⊆ K (a*b) s
  target : ∀ i, A.send i '' A.cell i ⊆ K (a*b) s
  complete : ∀ j x, x ∈ K (a*b) s → s-l < radial (a*b) x →
    ∃ i, A.start i = j ∧ x ∈ A.cell i
  descent : ∃ φ r t ε, A.Descent φ r t ε

theorem Rim.collar (h : D.Rim s l A) (hs : 0 < s) (hl : l < s) :
    ∃ P, D.Collar s (enlarged (a*b) (s-l)) P := by
  have hn : 3 ≤ a*b := D.layers.trans (Nat.le_mul_of_pos_left _ (by have := D.rows; omega))
  obtain ⟨_,_,_,_,hd⟩ := h.descent
  obtain ⟨P,hP,hp⟩ := hd.pair
  have he (i) : P i ⊆ A.cell i := fun y hy => ((hp i y).mp hy).1
  choose E hE h₁ h₂ h₃ using fun i => (h.link i).realize hn hs
    ((he i).trans (h.source i)) ((image_mono (he i)).trans (h.target i)) (hP i)
  apply D.collar_sum E hE h₁ h₂
  have hw : (∑ i, D.mass (mark (E i))) = ∑ j, chart a j (A.tally P j) := by
    simp only [h₃,Arrows.tally,map_add,Finset.sum_add_distrib,chart_layer]
  rw [hw]
  have hall (j : Fin b) (x : Plane) (hx : x ∉ enlarged (a*b) (s-l)) :
      A.tally P j x = mark (K (a*b) s) x := by
    apply Arrows.tally_eq h.single h.inj hp h.source h.target _ _ _ hx
    intro i y hy he'
    apply h.complete i y hy
    obtain ⟨hu,hv,_⟩ := (mem y).mp hy
    exact lt_of_not_ge fun ht => he' (K_subset hn (sub_pos.mpr hl) ((mem y).mpr ⟨hu,hv,ht⟩))
  filter_upwards [chart_cover hn hs (a := a) (b := b)] with x hx hu
  apply Eq.trans _ hx
  rw [Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [chart,AddMonoidHom.coe_mk,ZeroHom.coe_mk,copies]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· + ·) (hall j _ (by simpa only [spin_region] using hu))
    (hall j _ (by simpa only [spin_region,reflect_region] using hu))

end RegularDissection.Blocks.Steps
