import RegularDissection.OuterMove

/-! The inward operation commutes with all symmetries separately, even
though images of the sectors can overlap. -/
noncomputable section
open Pentagon Set Filter
namespace RegularDissection.Blocks.Wedge
open Steps
variable {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]

def fold (n N L : ℕ) [NeZero n] (s l : ℝ) := transfer (sector n s l) (inward N L)

variable (N L : ℕ) (s l : ℝ)
theorem transport (g : Plane → Plane) (π : Fin n ≃ Fin n)
    (hm : ∀ i x, g (inward N L i x) = inward N L (i.map π) (g x))
    (hc : ∀ i x, g x ∈ sector n s l (i.map π) ↔ x ∈ sector n s l i)
    (w : Signal) (x : Plane) :
    fold n N L s l w (g x) = fold n N L s l (w ∘ g) x := by
  have hi (i : Option (Fin n)) :
      (inward N L (π.optionCongr i)).symm (g x) = g ((inward N L i).symm x) := by
    apply (inward N L (π.optionCongr i)).symm_apply_eq.mpr
    have h := hm i ((inward N L i).symm x)
    rw [IsometryEquiv.apply_symm_apply] at h
    exact h
  simp only [fold,transfer,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finset.sum_apply,
    push,Pi.mul_apply,Function.comp_apply]
  apply (Equiv.sum_comp π.optionCongr _).symm.trans
  apply Finset.sum_congr rfl
  intro i _
  rw [hi]
  have he : g ((inward N L i).symm x) ∈ sector n s l (π.optionCongr i) ↔
      (inward N L i).symm x ∈ sector n s l i := hc _ _
  simp only [ink,he]

theorem fold_spin (i : Fin n) (w : Signal) (x : Plane) :
    fold n N L s l w (spin i x) = fold n N L s l (w ∘ spin i) x := by
  apply transport N L s l (spin i) (Equiv.addLeft i) (inward_spin i)
  rintro (_|j) y
  · exact spin_region i
  have h : -(i+j) + i = -j := by abel
  simp only [Option.map_some,Equiv.coe_addLeft,sector,mem_ofPred_eq,spin_region,
    ← spin_add,h]

theorem fold_flip (w : Signal) (x : Plane) :
    fold n N L s l w (reflectLinear x) = fold n N L s l (w ∘ reflectLinear) x := by
  apply transport N L s l reflectLinear (Equiv.neg (Fin n)) inward_reflect
  rintro (_|j) y
  · exact reflect_region
  have h : spin j (reflectLinear y) = reflectLinear (spin (-j) y) := by
    rw [flip_spin,neg_neg]
  simp only [Option.map_some,Equiv.neg_apply,sector,mem_ofPred_eq,reflect_region,
    neg_neg,h,reflect_twice,iff_comm]

theorem fold_copies (w : Signal) :
    copies a b (fold (a*b) N L s l w) = fold (a*b) N L s l (copies a b w) := by
  have he : copies a b w = ∑ i : Fin a, (w ∘ spin (-high b i) +
      (w ∘ reflectLinear) ∘ spin (-high b i)) := by
    funext x
    simp only [copies,Finset.sum_apply,Pi.add_apply,Function.comp_apply]
  rw [he,map_sum]
  funext x
  simp only [copies,fold_flip,fold_spin,Finset.sum_apply,map_add,Pi.add_apply]

end RegularDissection.Blocks.Wedge
