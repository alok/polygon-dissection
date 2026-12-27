import Mathlib.Tactic.Module
import RegularDissection.WedgeDepth
import RegularDissection.PairSums

/-! Split a half-open simplex into two translates of each of two cells. -/
noncomputable section
open Set Pentagon Filter
open OddFour (vertex bit)
open scoped Classical
namespace RegularDissection.Blocks.Wedge
open Steps
variable {n N L k : ℕ} {s : ℝ}

def cap (n : ℕ) (s : ℝ) : Set Plane := {x | s/2 ≤ u n x ∧ 0 ≤ v n x ∧ radial n x < s}
def otherCap (n : ℕ) (s : ℝ) : Set Plane := {x | 0 ≤ u n x ∧ s/2 ≤ v n x ∧ radial n x < s}
def left (n : ℕ) (s : ℝ) : Set Plane :=
  {x | 0 ≤ u n x ∧ u n x < s/4 ∧ 0 ≤ v n x ∧ v n x < s/2}
def rightCell (n : ℕ) (s : ℝ) : Set Plane :=
  {x | s/4 ≤ u n x ∧ u n x < s/2 ∧ 0 ≤ v n x ∧ v n x < s/2}

theorem cap_rule (n : ℕ) (s : ℝ) : PlaneRule (· ∈ cap n s) :=
  ((Coordinate.const (s/2)).le (u_affine n)).both
    (((Coordinate.const 0).le (v_affine n)).both ((radial_affine n).lt (Coordinate.const s)))

theorem left_rule (n : ℕ) (s : ℝ) : PlaneRule (· ∈ left n s) :=
  ((Coordinate.const 0).le (u_affine n)).both (((u_affine n).lt (Coordinate.const (s/4))).both
    (((Coordinate.const 0).le (v_affine n)).both ((v_affine n).lt (Coordinate.const (s/2)))))

variable [NeZero n]

theorem cap_image (hn : 3 ≤ n) (he : s = 4 * (L:ℝ) * N * k) :
    jump N L k (some (0 : Fin n)) (some 1) '' cap n s = otherCap n s := by
  let g := jump N L k (some (0 : Fin n)) (some 1)
  have h (x : Plane) : g x = x + ((s/4) • vertex n 1 + (-(s/4)) • vertex n 0) := by
    simp only [g,jump,move_apply,offset,← Nat.cast_smul_eq_nsmul ℝ,he]
    module
  obtain ⟨h₀,h₀'⟩ := vertex_zero (n := n) hn
  obtain ⟨h₁,h₁'⟩ := vertex_one (n := n) hn
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  change g x ∈ g '' _ ↔ _
  rw [g.injective.mem_set_image,h]
  simp only [cap,otherCap,mem_ofPred_eq,v,u_add,radial_add,u_smul,radial_smul,h₀,h₁,h₀',h₁']
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem left_image (hn : 3 ≤ n) (he : s = 4 * (L:ℝ) * N * k) :
    jump N L k none (some (0 : Fin n)) '' left n s = rightCell n s := by
  let g := jump N L k none (some (0 : Fin n))
  have h (x : Plane) : g x = x + (s/4) • vertex n 0 := by
    simp only [g,jump,move_apply,offset,← Nat.cast_smul_eq_nsmul ℝ,he]
    module
  obtain ⟨h₀,h₀'⟩ := vertex_zero (n := n) hn
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  change g x ∈ g '' _ ↔ _
  rw [g.injective.mem_set_image,h]
  simp only [left,rightCell,mem_ofPred_eq,v,u_add,radial_add,u_smul,radial_smul,h₀,h₀']
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end RegularDissection.Blocks.Wedge
