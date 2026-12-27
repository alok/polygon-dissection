import RegularDissection.UnifiedOffsets

/-! A full group acting on the unshifted prototype, and a smaller
dihedral group acting after each of a fixed list of translations. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Residues
open Unified
variable {ι τ : Type*} [Fintype ι] [Fintype τ] {a b n : ℕ}

def motions (a : ℕ) (f : ι → Motion) (A : τ → Plane) :
    ι ⊕ (τ × (Fin a × Bool)) → Motion
  | .inl i => f i
  | .inr (j,h) => (IsometryEquiv.constVAdd (A j)).trans (around h)

theorem motions_total (a : ℕ) (f : ι → Motion) (A : τ → Plane) (p : Weight) :
    total (motions a f A) p =
      total f p + ∑ j, dihedralSum a (shift (A j) p) := by
  simp_rw [← around_sum, ← shifted_total]
  funext x
  rw [total,Fintype.sum_sum_type,Fintype.sum_prod_type,Pi.add_apply,Finset.sum_apply]
  rfl

def cyclic (n : ℕ) (i : Fin n) : Motion := (spin i).toIsometryEquiv.symm

theorem cyclic_total (n : ℕ) (p : Weight) : total (cyclic n) p = rotations n p := rfl

theorem rotation_count (hn : 3 ≤ a*b) {A : τ → Plane}
    (h : OrbitTiling (a*b) (motions a (cyclic (a*b)) A) (mark (Fan.half (a*b)))) :
    CanDissect (a*b) (a*(b+2*Fintype.card τ)) := by
  exact h.complete hn (by simp; ring)

theorem dihedral_count (hn : 3 ≤ a*b) {A : τ → Plane}
    (h : OrbitTiling (a*b) (motions a (@around (a*b)) A) (mark (Fan.half (a*b)))) :
    CanDissect (a*b) (a*(2*b+2*Fintype.card τ)) := by
  exact h.complete hn (by simp; ring)

theorem ten {t : ℕ} (ht : 0 < t) {A : Unit → Plane}
    (h : OrbitTiling (2*t*3) (motions (2*t) (cyclic (2*t*3)) A) (mark (Fan.half (2*t*3)))) :
    CanDissect (6*t) (10*t) := by
  convert rotation_count (a := 2*t) (b := 3) (by omega) h using 1 <;> (try simp) <;> ring

theorem sixteen {t : ℕ} (ht : 0 < t) {A : Unit → Plane}
    (h : OrbitTiling (2*t*3) (motions (2*t) (@around (2*t*3)) A) (mark (Fan.half (2*t*3)))) :
    CanDissect (6*t) (16*t) := by
  convert dihedral_count (a := 2*t) (b := 3) (by omega) h using 1 <;> (try simp) <;> ring

end RegularDissection.Residues
