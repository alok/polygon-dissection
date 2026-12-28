import RegularDissection.StrictZero28

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct Schedule
variable {G : Diagram} {m : ℕ} [NeZero m] {s u : Fin m → ℂ → ℝ} {ε β : ℝ}

/-- It suffices to know how rotations act on *edges*. No symmetry
    hypothesis is imposed on the original real solution. -/
theorem turn_flow (hp : G.p ∣ m) (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi)
    (stable : ∀ j a : Fin m, ∀ x, G.edge a.val x (x+ray G.z G.t a.val) ↔
      G.edge (j+a).val (G.rot j.val x) (G.rot j.val x+ray G.z G.t (j+a).val))
    (original : UnitFlow G m ε u) (signed : UnitFlow G m β s)
    (fixed : ∀ j a : Fin m, ∀ x, s (j+a) (G.rot j.val x)=s a x) :
    UnitFlow G m ε (symm G u) := by
  have norm (c : ℝ) : (m:ℝ)⁻¹ * (∑ _j : Fin m, c) = c := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne m)]
  let D := fun a x => s a x-u a x
  have diff (a) (x) : symm G D a x = s a x - symm G u a x := by
    unfold symm D
    simp_rw [fixed]
    rw [sum_sub_distrib,mul_sub,norm]
  have row (i : ℤ) (x) : ∑ a ∈ labels m G.p i, D a x = 0 := by
    unfold D
    rw [sum_sub_distrib,signed.2.1,original.2.1,sub_self]
  have col (i : ℤ) (y) : ∑ a ∈ labels m G.q i, D a (y-ray G.z G.t a.val) = 0 := by
    unfold D
    rw [sum_sub_distrib,signed.2.2,original.2.2,sub_self]
  obtain ⟨r,t⟩ := symm_layers hp hq ht row col
  refine ⟨?_,?_,?_⟩
  · intro a x
    unfold symm
    split
    · rename_i g
      calc
        ε = _ := (norm ε).symm
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
          intro j _
          simpa only [ite_eq_left ((stable j a x).mp g)] using original.1 (j+a) (G.rot j.val x)
    · rename_i g
      rw [sum_eq_zero,mul_zero]
      intro j _
      simpa only [ite_eq_right (mt (stable j a x).mpr g)] using original.1 (j+a) (G.rot j.val x)
  · intro i x
    have e := r i x
    simp_rw [diff] at e
    rw [sum_sub_distrib,signed.2.1,sub_eq_zero] at e
    exact e.symm
  · intro i y
    have e := t i y
    simp_rw [diff] at e
    rw [sum_sub_distrib,signed.2.2,sub_eq_zero] at e
    exact e.symm

end RegularDissection.Frame.Central
