import RegularDissection.Rhombi

/-! All first edges are rotations of the same vector. -/
noncomputable section
open Set Pentagon
open OddFour (alpha)

namespace RegularDissection
variable {a n : ℕ}

def opposite (ha : 2 ≤ a) : Fin (2*a) := ⟨a,by omega⟩

theorem spin_opposite (ha : 2 ≤ a) (x : Plane) : spin (opposite ha) x = -x := by
  have h : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have ht : 2 * Real.pi * ((opposite ha).val : ℝ) / (↑(2*a : ℕ) : ℝ) = Real.pi := by
    simp only [opposite, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [spin, ht]
  apply Pentagon.Plane.ext <;> simp

theorem det_spin (i : Fin n) (x y : Plane) :
    planeDet (spin i x) (spin i y) = planeDet x y := by
  simp only [planeDet, spin, linearRotate_apply_zero, linearRotate_apply_one]
  linear_combination (x 0 * y 1 - x 1 * y 0) *
    Real.sin_sq_add_cos_sq (2 * Real.pi * (i.val : ℝ) / n)

namespace Radii
open Fan

def vertical (n : ℕ) : Plane := !₂[0,height n]

private theorem angle {j : ℕ} (i : Fin n) (h : 2*i.val = j) :
    2 * Real.pi * (i.val : ℝ) / n = (j : ℝ) * alpha n := by
  rw [← h, alpha]
  push_cast
  ring

private theorem even_edge [NeZero n] {j : ℕ} (i : Fin n) (hi : 2*i.val = j) :
    edge n j = -spin (-i) (vertical n) := by
  have h : j % 2 = 0 := by omega
  have h' : (j+1)%2 ≠ 0 := by omega
  have neg (x : Plane) : spin (-i) x = reflectIsometry (spin i (reflectIsometry x)) := by
    rw [reflect_spin, reflectIsometry_involutive]
  rw [neg, spin, angle i hi]
  have hs : radius n (j+1) = Real.cos (j * alpha n + alpha n) := by
    unfold radius
    push_cast
    ring_nf
  rw [edge, point, point, hs, Real.cos_add]
  apply Pentagon.Plane.ext <;>
    simp [ray, h, h', upper, vertical, right, height, radius]

private theorem odd_edge {j : ℕ} (i : Fin n) (hi : 2*i.val = j+1) :
    edge n j = spin i (vertical n) := by
  have h : j % 2 ≠ 0 := by omega
  have h' : (j+1)%2 = 0 := by omega
  rw [spin, angle i hi]
  have hs : radius n j = Real.cos (((j : ℝ) + 1) * alpha n - alpha n) := by
    unfold radius
    ring_nf
  rw [edge, point, point, hs, Real.cos_sub]
  apply Pentagon.Plane.ext <;>
    simp [ray, h, h', upper, vertical, right, height, radius]

theorem common_edge (ha : 2 ≤ a) (j : Fin (a-1)) :
    ∃ i : Fin (2*a), edge (2*a) j.val = spin i (vertical (2*a)) := by
  let _ : NeZero (2*a) := ⟨by omega⟩
  by_cases h : j.val%2 = 0
  · let i : Fin (2*a) := ⟨j.val/2,by omega⟩
    refine ⟨opposite ha + -i, ?_⟩
    rw [spin_add, spin_opposite]
    exact even_edge i (by dsimp [i]; omega)
  · exact ⟨⟨(j.val+1)/2,by omega⟩, odd_edge _ (by dsimp; omega)⟩

end Radii
end RegularDissection
