import RegularDissection.Initial
import OddFour.Bonds

/-! Parity of the coverage. Addition is implemented by symmetric difference. -/
noncomputable section
open Set Pentagon Filter
open OddFour (bit Rule)
open scoped Classical
namespace RegularDissection.Blocks

abbrev Signal := Plane → ZMod 2
def ink (E : Set Plane) : Signal := fun p => bit (p ∈ E)

def push (g : Motion) (u : Signal) : Signal := fun p => u (g.symm p)

theorem push_ink (g : Motion) (E : Set Plane) : push g (ink E) = ink (g '' E) := by
  funext p
  have he : g.symm p ∈ E ↔ p ∈ g '' E := by
    refine ⟨fun h => ⟨_,h,g.apply_symm_apply _⟩,?_⟩
    rintro ⟨x,h,rfl⟩
    rwa [IsometryEquiv.symm_apply_apply]
  rw [push,ink,ink,he]

theorem signal_cancel (u v : Signal) : u + v + v = u := by
  funext x
  simp only [Pi.add_apply,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem toggle (E F : Set Plane) :
    ink {x | ¬ (x ∈ E ↔ x ∈ F)} = ink E + ink F := by
  funext x
  by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;>
    simp [ink,he,hf,CharTwo.add_self_eq_zero]

theorem ink_nat (E : Set Plane) (p : Plane) : (mark E p : ZMod 2) = ink E p := by
  rw [mark_apply,ink,bit]; split <;> simp

theorem rule_image {E : Set Plane} (h : PlaneRule (· ∈ E)) (g : Motion) :
    PlaneRule (· ∈ g '' E) := by
  apply (h.comp g.symm).congr
  intro p
  refine ⟨fun h => ⟨_,h,g.apply_symm_apply _⟩,?_⟩
  rintro ⟨x,h,rfl⟩
  rwa [IsometryEquiv.symm_apply_apply]

variable {a b : ℕ} [NeZero a] [NeZero b]
omit [NeZero a] in
theorem sum_copies (u v : Signal) : copies a b (u+v) = copies a b u + copies a b v :=
  funext (copies_add u v)

omit [NeZero a] in
theorem copies_zero : copies a b (0 : Signal) = 0 := by funext x; simp [copies]

omit [NeZero a] in
theorem copies_congr {u v : Signal} (he : u =ᶠ[residual Plane] v) :
    copies a b u =ᶠ[residual Plane] copies a b v := by
  have h : ∀ᶠ p in residual Plane, ∀ i : Index a, u (branch b i p) = v (branch b i p) :=
    eventually_all.mpr fun i => residual_move (branch b i) (p := fun x => u x = v x) he
  filter_upwards [h] with p hp
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (hp (i,false)) (hp (i,true))

namespace Steps
variable (D : Steps a b)

def parity (E : Set Plane) : Signal := fun p => D.count E p

theorem parity_ends (E : Set Plane) :
    D.parity E = copies a b (ink E + push D.G (ink E)) := by
  funext x
  simp only [parity,count_copies,copies,ends,Nat.cast_sum,Nat.cast_add,ink_nat,Pi.add_apply,push]

theorem parity_toggle (E F : Set Plane) :
    D.parity {x | ¬ (x ∈ E ↔ x ∈ F)} = D.parity E + D.parity F := by
  have h : push D.G (ink E + ink F) = push D.G (ink E) + push D.G (ink F) := rfl
  rw [D.parity_ends,toggle,h,add_add_add_comm,sum_copies,← D.parity_ends,← D.parity_ends]

end Steps
end RegularDissection.Blocks
