import RegularDissection.CommonAllocation
import RegularDissection.PlaneRule

/-! Three full dihedral orbits from a pair of first positions.
No symmetry or incidence condition is imposed on the third motion G. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Common
open Unified Residues
variable {a n : ℕ} [NeZero a] {p q : Weight} {I : Type*} [Fintype I]

theorem rule_pull (G : Motion) (hp : HasRule p) : HasRule (pull G p) :=
  PlaneRule.comp (p := fun x => 0 < p x) hp G.symm

omit [NeZero a] in
theorem complementary (G : Motion) (hp : HasRule p) (hq : HasRule q)
    (he : rotations a (pull G q) = rotations a (reflect (pull G p))) :
    Gives (@around a) (cyclic a) (fun _ : Unit => G)
      (dihedralSum a (p+q)) (dihedralSum a (pull G p)) := by
  refine ⟨p+q,hp.add hq,around_sum a _,?_⟩
  rw [after,Fintype.sum_unique,cyclic_total]
  change rotations a (pull G p + pull G q) = _
  rw [rotations_add,he]
  rfl

theorem twoEnds (G : Motion) (i : Fin a) (hp : HasRule p) (hq : HasRule q)
    (he : pull G q = turn i (reflect (pull G p))) :
    Gives (@around a) (cyclic a) (fun _ : Unit => G)
      (dihedralSum a (p+q)) (dihedralSum a (pull G p)) :=
  complementary G hp hq (by rw [he,rotations_turn])

def mate (G : Motion) (i : Fin a) (p : Weight) :=
  pull G.symm (turn i (reflect (pull G p)))

theorem paired (G : Motion) (i : Fin a) (hp : HasRule p) :
    Gives (@around a) (cyclic a) (fun _ : Unit => G)
      (dihedralSum a (p + mate G i p)) (dihedralSum a (pull G p)) := by
  apply twoEnds G i hp (rule_pull G.symm ((rule_pull G hp).reflect.turn i))
  funext z
  simp only [pull,IsometryEquiv.symm_symm,IsometryEquiv.apply_symm_apply]

theorem three_orbits (G : Motion) (i : I → Fin a) (w : I → Weight) (hw : ∀ j, HasRule (w j))
    (hn : 3 ≤ n)
    (h : (∑ j, dihedralSum a (w j + mate G (i j) (w j) + pull G (w j))) =ᶠ[residual Plane]
      mark (Fan.frame n)) :
    CanDissect n (3*a) := by
  have hp := Gives.sum fun j => paired G (i j) (hw j)
  have he : (∑ j, dihedralSum a (w j + mate G (i j) (w j))) +
      (∑ j, dihedralSum a (pull G (w j))) =ᶠ[residual Plane] mark (Fan.frame n) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← dihedralSum_add]
    exact h
  convert hp.realize hn he using 1
  simp
  ring

end RegularDissection.Common
