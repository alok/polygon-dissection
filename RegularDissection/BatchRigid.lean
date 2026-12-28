import RegularDissection.BatchMotion
import Mathlib.Analysis.Complex.Isometry

/-! The common motion table (127) in the same plane as the question.
The auxiliary rotation about 1 advances the second positions. -/
noncomputable section
open Pentagon
namespace RegularDissection.Batch
open Unified Common

def rigid (r : Circle) (a b : ℂ) : Motion :=
  let e := complexToPlane.toIsometryEquiv
  (((e.symm.trans (IsometryEquiv.constVAdd (-a))).trans
    (_root_.rotation r).toIsometryEquiv).trans (IsometryEquiv.constVAdd b)).trans e

theorem rigid_apply (r : Circle) (a b z : ℂ) :
    rigid r a b (complexToPlane z) = complexToPlane (r*(z-a)+b) := by
  change complexToPlane (b+(r:ℂ)*(-a+complexToPlane.symm (complexToPlane z))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  congr 1
  ring

theorem rigid_pow (r : Circle) (a z : ℂ) (j : ℕ) :
    (rigid r a a ^ j) (complexToPlane z) = complexToPlane ((r:ℂ)^j*(z-a)+a) := by
  induction j with
  | zero => rw [pow_zero,pow_zero,one_mul,sub_add_cancel]; rfl
  | succ i ih =>
    rw [pow_succ',IsometryEquiv.mul_apply,ih,rigid_apply,add_sub_cancel_right,
      pow_succ',mul_assoc]

theorem whole {ρ : Circle} {a : ℕ} (ha : (ρ:ℂ)^a = 1) :
    rigid ρ 0 0 ^ a = 1 := by
  apply IsometryEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := complexToPlane.surjective x
  rw [rigid_pow,ha,one_mul,sub_zero,add_zero]
  rfl

theorem advance {ρ ω : Circle} {d : ℕ} {v : ℂ} (l : Circle)
    (hd : ∃ k : ℕ, (ω:ℂ)^d = (ρ:ℂ)^k) (hv : (ω:ℂ)^d * v = v) :
    ∃ k : ℕ, rigid l 1 v * rigid ω 1 1 ^ d = rigid ρ 0 0 ^ k * rigid l 1 v := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_⟩
  apply IsometryEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := complexToPlane.surjective x
  rw [IsometryEquiv.mul_apply,IsometryEquiv.mul_apply,rigid_pow,rigid_apply,
    rigid_apply,rigid_pow,add_sub_cancel_right,sub_zero,add_zero,← hk,
    mul_add,hv,mul_left_comm (l:ℂ)]

def table (a d : ℕ) (ρ ω l : Circle) (v : ℂ) :=
  group (turns (rigid ρ 0 0) a) (fun i => turns (rigid ρ 0 0) a i * rigid l 1 v)
    (rigid ω 1 1) d

theorem last_choice {a d : ℕ} {ρ ω : Circle} {v : ℂ} (l : Circle)
    (ha : (ρ:ℂ)^a = 1) (hd : ∃ k : ℕ, (ω:ℂ)^d = (ρ:ℂ)^k)
    (hv : (ω:ℂ)^d * v = v) {p : Weight} (hp : HasRule p) (j : ℕ) :
    let F := table a d ρ ω l v
    let A := turns (rigid ρ 0 0) a
    let q := pull (rigid ω 1 1 ^ j) p
    let U := total F p + total A q
    Omits F U (total A p) ∧ Omits F U (total A q) :=
  change_first _ (closes (whole ha) (advance l hd hv)) hp j

end RegularDissection.Batch
