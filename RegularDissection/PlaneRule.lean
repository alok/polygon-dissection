import RegularDissection.Slots
import RegularDissection.Multiplicity
import OddFour.Pattern

/-! Transport an affine decision rule by any plane isometry. -/
noncomputable section
open Set Pentagon Complex Filter
open OddFour (Form Flat Rule fixedPoints_closed fixedPoints_interior_eq_empty)
namespace RegularDissection
open Blocks

def PlaneRule (p : Plane → Prop) := Rule fun z => p (complexToPlane z)

namespace PlaneRule
variable {p q : Plane → Prop}

def act (g : Motion) (z : ℂ) := complexToPlane.symm (g (complexToPlane z))

@[simp] theorem act_apply (g : Motion) (z : ℂ) :
    complexToPlane (act g z) = g (complexToPlane z) := by simp [act]

theorem flat (g : Motion) : Flat (act g) := by
  let e := complexToPlane.toIsometryEquiv
  let f := ((e.trans g).trans e.symm).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have h (z : ℂ) : act g z = z.re • f.linear 1 + z.im • f.linear I + f 0 := by
    change f z = _
    rw [← map_smul,← map_smul,← map_add]
    have he : z.re • (1 : ℂ) + z.im • I = z := by
      simp only [Complex.real_smul,mul_one,re_add_im]
    rw [he]
    simpa only [vadd_eq_add,add_zero] using f.map_vadd 0 z
  refine ⟨⟨(f.linear 1).re,(f.linear I).re,(f 0).re,?_⟩,
    ⟨(f.linear 1).im,(f.linear I).im,(f 0).im,?_⟩⟩ <;>
    intro z <;> simp [h,mul_comm]

theorem comp (hp : PlaneRule p) (g : Motion) : PlaneRule (fun x => p (g x)) := by
  apply (Rule.comp hp (flat g)).congr
  intro z
  rw [act_apply]

theorem congr (hp : PlaneRule p) (he : ∀ x, p x ↔ q x) : PlaneRule q :=
  Rule.congr hp fun _ => he _

theorem both (hp : PlaneRule p) (hq : PlaneRule q) : PlaneRule (fun x => p x ∧ q x) :=
  Rule.both hp hq

theorem neg (hp : PlaneRule p) : PlaneRule (fun x => ¬p x) := Rule.neg hp

theorem toggle (hp : PlaneRule p) (hq : PlaneRule q) :
    PlaneRule (fun x => ¬ (p x ↔ q x)) := Rule.neg (Rule.iff hp hq)

theorem lookup {ι : Type} [Finite ι] {f : Plane → ι → Prop}
    (h : ∀ i, PlaneRule (fun x => f x i)) (q : (ι → Prop) → Prop) :
    PlaneRule (fun x => q (f x)) := Rule.lookup (f := fun z => f (complexToPlane z)) h q

theorem some {ι : Type} [Finite ι] {p : ι → Plane → Prop} (h : ∀ i, PlaneRule (p i)) :
    PlaneRule (fun x => ∃ i, p i x) := Rule.some_index h

theorem every {ι : Type} [Finite ι] {p : ι → Plane → Prop} (h : ∀ i, PlaneRule (p i)) :
    PlaneRule (fun x => ∀ i, p i x) := Rule.every h

end PlaneRule

theorem eventual_distinct (g h : Motion) : ∀ᶠ x in residual Plane, g x = h x → g = h := by
  by_cases he : g = h
  · exact Eventually.of_forall fun _ _ => he
  have hne : h⁻¹ * g ≠ 1 := mt inv_mul_eq_one.mp (Ne.symm he)
  have hf : ∀ᶠ x in residual Plane, (h⁻¹ * g) x ≠ x :=
    residual_of_dense_open (fixedPoints_closed _).isOpen_compl
      (interior_eq_empty_iff_dense_compl.mp (fixedPoints_interior_eq_empty hne))
  filter_upwards [hf] with x hx e
  exact (hx (by rw [IsometryEquiv.mul_apply,e,IsometryEquiv.inv_apply_self])).elim

end RegularDissection
