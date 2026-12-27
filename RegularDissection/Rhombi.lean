import RegularDissection.Radii
import RegularDissection.Parallelogram

/-! A reflected pair of consecutive radial triangles is a parallelogram.
The reflecting line is either the real axis or the ray through the vertex. -/

noncomputable section
open Set Pentagon
open OddFour (alpha)
open OddFour.Triangle (region)

namespace RegularDissection.Radii
open Fan
variable {n a j : ℕ}

def axis (hn : 3 ≤ n) (j : ℕ) : Fin n :=
  if j % 2 = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

def flip (hn : 3 ≤ n) (j : ℕ) := reflectLinear.trans (spin (axis hn j))

theorem flip_apply (hn : 3 ≤ n) (j : ℕ) (x : Plane) :
    flip hn j x = spin (axis hn j) (reflectIsometry x) := rfl

theorem fixes (hn : 3 ≤ n) (j : ℕ) : flip hn j (ray n j) = ray n j := by
  rw [flip_apply]
  by_cases h : j % 2 = 0
  · simp only [axis, h, ↓reduceIte, ray, spin, Nat.cast_one, mul_one]
    rw [show 2 * Real.pi / n = 2 * alpha n by unfold alpha; ring]
    apply Pentagon.Plane.ext <;>
      simp [linearRotate_apply_zero, linearRotate_apply_one, upper, right, height,
        Real.cos_two_mul, Real.sin_two_mul]
    · linear_combination 2 * Real.cos (alpha n) * Real.sin_sq_add_cos_sq (alpha n)
    · ring
  · apply Pentagon.Plane.ext <;> simp [ray, axis, h, spin]

private theorem reflected_ray (hn : 3 ≤ n) (j : ℕ) :
    flip hn j (ray n (j+1)) + ray n (j+1) = (2 * right n) • ray n j := by
  rw [flip_apply]
  by_cases he : j%2 = 0
  · have h : (j+1)%2 ≠ 0 := by omega
    have ht : 2 * Real.pi / n = 2 * alpha n := by unfold alpha; ring
    apply Pentagon.Plane.ext <;>
      simp [axis, spin, ray, h, he, ht, upper, right, height, Real.cos_two_mul, Real.sin_two_mul] <;>
      ring
  · have h : (j+1)%2 = 0 := by omega
    apply Pentagon.Plane.ext <;> simp [axis, spin, ray, h, he, upper, two_mul]

private theorem adjacent_sum (n j : ℕ) :
    radius n j + radius n (j+2) = radius n (j+1) * (2 * right n) := by
  simp only [radius, right, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (j : ℝ) * alpha n = (j+1 : ℝ) * alpha n - alpha n by ring,
    show (j+2 : ℝ) * alpha n = (j+1 : ℝ) * alpha n + alpha n by ring,
    ← Real.two_mul_cos_mul_cos]
  ring

theorem reflection (hn : 3 ≤ n) (j : ℕ) :
    flip hn j (point n (j+1)) = point n j + point n (j+2) - point n (j+1) := by
  have hr : ray n (j+2) = ray n j := by unfold ray; rw [show (j+2)%2 = j%2 by omega]
  rw [eq_sub_iff_add_eq, point, point, point, map_smul, ← smul_add, reflected_ray, hr,
    ← add_smul, adjacent_sum, smul_smul]

def edge (n j : ℕ) := point n (j+1) - point n j
def rhombus (n j : ℕ) := parallelogram (point n j) (edge n j) (edge n (j+1))

theorem area (ha : 2 ≤ a) (hj : j+2 ≤ a) :
    planeDet (edge (2*a) j) (edge (2*a) (j+1)) ≠ 0 := by
  have he (x y z : Plane) : planeDet (y-x) (z-y) = planeSide y z x := by
    simp only [planeSide, planeDet, plane_sub_apply]
    ring
  rw [edge, edge, he]
  exact nondegenerate ha hj

theorem reflected_pair (hn : 3 ≤ n) (j : ℕ) :
    cell n j ∪ flip hn j '' cell n j = rhombus n j := by
  have ha : flip hn j (point n j) = point n j := by rw [point, map_smul, fixes]
  have hb : flip hn j (point n (j+2)) = point n (j+2) := by
    have hr : ray n (j+2) = ray n j := by unfold ray; rw [show (j+2)%2 = j%2 by omega]
    rw [point, hr, map_smul, fixes]
  have img (x y z : Plane) : flip hn j '' region x y z =
      region (flip hn j x) (flip hn j y) (flip hn j z) := by
    let f := (flip hn j).toLinearEquiv.toLinearMap
    change f '' convexHull ℝ {x,y,z} = _
    rw [LinearMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton]
    rfl
  rw [cell, img, reflection, ha, hb, rhombus, Parallelogram.diagonal, edge, edge,
    add_sub_cancel, add_sub_cancel]
  have swap (x y z : Plane) : region x y z = region y x z := by
    rw [region_cycle x y z, region_flip y z x]
  rw [swap (point n (j+1)), swap (_ + _ - _), add_sub_assoc]

end RegularDissection.Radii
