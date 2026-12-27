import RegularDissection.OrbitTiling
import RegularDissection.Blocks

/-! Pass from the full symmetry group of the polygon to any rotation
subgroup and a reflection. Each residue may use any representative. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Unified
open Blocks
variable {a b : ℕ} [NeZero a] [NeZero b]

omit [NeZero a] in
theorem high_spin (i : Fin a) : spin (high b i) = spin i := by
  have hv : (high b i).val = 0 + b*i.val := rfl
  rw [spin,spin,hv,zero_add,Nat.cast_mul,Nat.cast_mul]
  have hb : (b:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  congr 1
  field_simp

theorem layer_sum {M : Type*} [AddCommMonoid M] {r : Fin b → Fin (a*b)}
    (hr : Function.Injective (layer a b ∘ r)) (w : Fin (a*b) → M) :
    ∑ i : Fin a, ∑ j : Fin b, w (r j + high b i) = ∑ i, w i := by
  let F : Fin a × Fin b → Fin (a*b) := fun p => r p.2 + high b p.1
  have hf : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp⟩
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    change r j + high b i = r l + high b k at he
    have hj : j = l := hr (by simpa using congrArg (layer a b) he)
    subst l
    rw [high_injective (add_left_cancel he)]
  simpa only [Fintype.sum_prod_type,Equiv.ofBijective_apply,F] using
    Equiv.sum_comp (Equiv.ofBijective F hf) w

theorem rotations_layers {r : Fin b → Fin (a*b)}
    (hr : Function.Injective (layer a b ∘ r)) (p : Weight) :
    rotations a (∑ j, turn (r j) p) = rotations (a*b) p := by
  funext x
  simpa only [rotations,Finset.sum_apply,turn,spin_add,high_spin] using
    layer_sum hr (fun k => p (spin k x))

theorem dihedral_layers {r : Fin b → Fin (a*b)}
    (hr : Function.Injective (layer a b ∘ r)) (p : Weight) :
    dihedralSum a (∑ j, turn (r j) p) = dihedralSum (a*b) p := by
  have he : reflect (∑ j, turn (r j) p) = ∑ j, turn (-r j) (reflect p) := by
    simp_rw [← reflect_turn]
    funext x
    simp only [reflect,Finset.sum_apply]
  have hi : Function.Injective (layer a b ∘ fun j => -r j) :=
    fun i j h => hr (by simpa using h)
  rw [dihedralSum,he,rotations_layers hr,rotations_layers hi,dihedralSum]

end RegularDissection.Unified
