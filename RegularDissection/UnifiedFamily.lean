import RegularDissection.UnifiedLayers

/-! Two lists of arbitrary whole-plane motions. Each entry of F gets
all dihedral images, each entry of G only its rotation images. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Unified
open Blocks
abbrev Motion := Plane ≃ᵢ Plane
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b n : ℕ}

def family (a : ℕ) (F : ι → Motion) (G : κ → Motion) :
    ((Fin a × Bool) × ι) ⊕ (Fin a × κ) → Motion
  | .inl (h,i) => (F i).trans (around h)
  | .inr (h,j) => (G j).trans (spin h).toIsometryEquiv.symm

theorem family_total (a : ℕ) (F : ι → Motion) (G : κ → Motion) (w : Weight) :
    total (family a F G) w = dihedralSum a (total F w) + rotations a (total G w) := by
  rw [← around_sum]
  funext x
  rw [total,Fintype.sum_sum_type,Pi.add_apply]
  conv => lhs; lhs; rw [Fintype.sum_prod_type]
  conv => lhs; rhs; rw [Fintype.sum_prod_type]
  rfl

/-- The number of sides is independent of the rotation order here. -/
theorem realize (hn : 3 ≤ n) {F : ι → Motion} {G : κ → Motion} {w : Weight}
    (hw : HasRule w)
    (h : dihedralSum a (total F w) + rotations a (total G w) =ᶠ[residual Plane]
      mark (Fan.frame n)) :
    CanDissect n (a * (2 * Fintype.card ι + Fintype.card κ)) :=
  weighted_frame (f := family a F G) hn hw ((family_total a F G w) ▸ h) (by simp; ring)

variable [NeZero a] [NeZero b]

def layers (a b : ℕ) [NeZero a] [NeZero b] (p : Weight) :=
  ∑ j : Fin b, turn (low a j) p

theorem layers_count (a b : ℕ) [NeZero a] [NeZero b] (p : Weight) :
    dihedralSum a (layers a b p) = dihedralSum (a*b) p :=
  dihedral_layers (by intro i j h; simpa using h) p

theorem complete {δ : Type*} [Fintype δ] {g : δ → Motion}
    (hn : 3 ≤ a*b) (h : OrbitTiling a g (layers a b (mark (Fan.half (a*b))))) :
    CanDissect (a*b) (Fintype.card δ) := by
  obtain ⟨w,hw,he⟩ := h
  rw [layers_count] at he
  exact weighted_frame hn hw (he.trans (fundamental_count hn)) rfl

end RegularDissection.Unified
