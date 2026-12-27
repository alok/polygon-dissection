import RegularDissection.Carry
import RegularDissection.Displacements

/-! The two ways to orient a copy. Each forward edge has one source,
seen in the outgoing list at its tail and the incoming list at its head. -/
noncomputable section
open Pentagon
namespace RegularDissection.Blocks
variable {a b : ℕ} [NeZero a] [NeZero b]

abbrev Index (a : ℕ) := Fin a × Bool
abbrev Label (a : ℕ) := Bool × Index a
abbrev Node (b : ℕ) := Plane × Fin b
abbrev Motion := Plane ≃ᵢ Plane

def base (a : ℕ) [NeZero a] (x : Node b) : Motion :=
  (IsometryEquiv.addRight x.1).trans (spin (low a x.2)).toIsometryEquiv

omit [NeZero b] in
theorem base_apply (x : Node b) (p : Plane) : base a x p = spin (low a x.2) (p + x.1) := rfl

@[simp] theorem base_origin (p : Plane) : base a (0 : Node b) p = p := by
  change spin (low a (0 : Fin b)) (p+0) = p
  simp

def branch (b : ℕ) [NeZero b] (i : Index a) : Motion :=
  (spin (-high b i.1)).toIsometryEquiv.trans (if i.2 then reflectIsometry else 1)

namespace Steps
variable (D : Steps a b)

def G : Motion := (IsometryEquiv.addRight D.v).trans (spin (1 : Fin (a*b))).toIsometryEquiv

theorem G_apply (p : Plane) : D.G p = spin (1 : Fin (a*b)) (p + D.v) := rfl

theorem back_apply (p : Plane) : D.G.symm p = spin (-(1 : Fin (a*b))) p - D.v := by
  apply D.G.injective
  rw [IsometryEquiv.apply_symm_apply,G_apply,sub_add_cancel,spin_spin_neg]

def slot (t : Label a) : Motion :=
  if t.1 = t.2.2 then branch b t.2 else (branch b t.2).trans D.G.symm

def source (x : Node b) (t : Label a) : Motion := (base a x).trans (D.slot t)

theorem source_apply (x : Node b) (t : Label a) (p : Plane) :
    D.source x t p = D.slot t (base a x p) := rfl

theorem false_out (i : Fin a) (p : Plane) :
    D.slot (false,i,false) p = spin (-high b i) p := rfl
theorem true_out (i : Fin a) (p : Plane) :
    D.slot (false,i,true) p = D.G.symm (reflectLinear (spin (-high b i) p)) := rfl
theorem false_in (i : Fin a) (p : Plane) :
    D.slot (true,i,false) p = D.G.symm (spin (-high b i) p) := rfl
theorem true_in (i : Fin a) (p : Plane) :
    D.slot (true,i,true) p = reflectLinear (spin (-high b i) p) := rfl

theorem reflect_index (i : Fin (a*b)) (p : Plane) :
    reflectLinear (spin i p) = spin (-i) (reflectLinear p) := reflect_spin _ _

@[simp] theorem reflect_twice (p : Plane) : reflectLinear (reflectLinear p) = p :=
  reflectIsometry_involutive p

theorem forward_apply (x : Node b) (i : Index a) (p : Plane) :
    spin (-high b (i.1 + carry a x.2)) (base a (D.model.forward x i) p) =
      spin (1 : Fin (a*b)) (spin (-high b i.1) (base a x p) +
        (if i.2 then reverse (a*b) D.v else D.v)) := by
  change spin _ (spin (low a (x.2+1)) (p + (x.1 + spin (-low a x.2) (vector a b D.v i)))) = _
  have he : -high b (i.1 + carry a x.2) + low a (x.2+1) =
      1 + (-high b i.1 + low a x.2) := by rw [high_add,next_layer]; abel
  rw [← spin_add,he,spin_add,spin_add,← add_assoc,map_add,spin_spin_neg,map_add,vector,spin_neg_spin]
  rfl

def nextIndex (a : ℕ) [NeZero a] (j : Fin b) : Equiv.Perm (Index a) :=
  (Equiv.addRight (carry a j)).prodCongr (Equiv.refl _)

theorem same_source (x : Node b) (i : Index a) :
    D.source (D.model.forward x i) (true,nextIndex a x.2 i) = D.source x (false,i) := by
  ext p : 1
  rw [source_apply,source_apply]
  have h := D.forward_apply x i p
  rcases i with ⟨i,_|_⟩
  · change D.slot (true,i+carry a x.2,false) _ = _
    rw [false_in,false_out,h]
    exact D.G.symm_apply_apply _
  change D.slot (true,i+carry a x.2,true) _ = _
  rw [true_in,true_out,h]
  apply D.G.injective
  rw [IsometryEquiv.apply_symm_apply,G_apply,reflect_index,map_add,spin_spin_neg]
  simp only [ite_true,reverse,map_add,map_neg,reflect_index,neg_neg,reflect_twice,neg_add_cancel_right]

end Steps
end RegularDissection.Blocks
