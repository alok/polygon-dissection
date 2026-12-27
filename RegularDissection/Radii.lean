import RegularDissection.Peel
import RegularDissection.Bisect

/-! A planar tiling of one fundamental triangle of a regular even polygon.
Starting at a vertex, alternate between the two bounding rays at distances
`cos(jπ/n)`. The last point is the origin. -/

noncomputable section
open Set Pentagon
open OddFour (alpha)
open OddFour.Triangle (region)

namespace RegularDissection.Radii
open Fan
variable {n a j : ℕ}

def radius (n j : ℕ) := Real.cos (j * alpha n)
def ray (n j : ℕ) : Plane := if j % 2 = 0 then upper n else !₂[1,0]
def point (n j : ℕ) := radius n j • ray n j
def cell (n j : ℕ) := region (point n (j+1)) (point n j) (point n (j+2))
def rest (n j : ℕ) := region (point n (j+1)) (point n j) 0

theorem start (n : ℕ) : rest n 0 = half n := by
  have h₀ : point n 0 = upper n := by simp [point, radius, ray]
  have h₁ : point n 1 = Fan.midpoint n := by
    apply Pentagon.Plane.ext <;> simp [point, radius, ray, Fan.midpoint, right]
  rw [rest, h₀, h₁, half, region_cycle 0]

private theorem angle_end (ha : 2 ≤ a) : (a : ℝ) * alpha (2*a) = Real.pi/2 := by
  have h : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  unfold alpha
  push_cast
  field_simp

theorem finish (ha : 2 ≤ a) : point (2*a) a = 0 := by
  rw [point, radius, angle_end ha, Real.cos_pi_div_two, zero_smul]

private theorem angle_pos (ha : 2 ≤ a) : 0 < alpha (2*a) :=
  div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < 2*a))

theorem radius_pos (ha : 2 ≤ a) (hj : j < a) : 0 < radius (2*a) j := by
  have ht := angle_pos ha
  have h : (j : ℝ) < a := by exact_mod_cast hj
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) j],
    (mul_lt_mul_of_pos_right h ht).trans_eq (angle_end ha)⟩

private theorem inward (ha : 2 ≤ a) (hj : j+2 ≤ a) :
    ∃ t : ℝ, point (2*a) (j+2) = t • point (2*a) j ∧ 0 ≤ t ∧ t < 1 := by
  have ht := angle_pos ha
  have hpos := radius_pos ha (by omega : j < a)
  have hle : ((j+2 : ℕ) : ℝ) * alpha (2*a) ≤ Real.pi/2 := by
    rw [← angle_end ha]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) ht.le
  have hnn : 0 ≤ radius (2*a) (j+2) :=
    Real.cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0)
      (by positivity), hle⟩
  have hlt : radius (2*a) (j+2) < radius (2*a) j :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) hle
      (mul_lt_mul_of_pos_right (by push_cast; linarith) ht)
  refine ⟨radius (2*a) (j+2) / radius (2*a) j, ?_, div_nonneg hnn hpos.le,
    (div_lt_one hpos).mpr hlt⟩
  have hr : ray (2*a) (j+2) = ray (2*a) j := by
    unfold ray
    rw [show (j+2)%2 = j%2 by omega]
  rw [point, hr, point, smul_smul, div_mul_cancel₀ _ hpos.ne']

theorem nondegenerate (ha : 2 ≤ a) (hj : j+2 ≤ a) :
    planeSide (point (2*a) (j+1)) (point (2*a) (j+2)) (point (2*a) j) ≠ 0 := by
  obtain ⟨t,he,_,hlt⟩ := inward ha hj
  have hs := (positive (by omega : 3 ≤ 2*a)).2
  have h₀ := radius_pos ha (by omega : j < a)
  have h₁ := radius_pos ha (by omega : j+1 < a)
  have h : planeSide 0 (point (2*a) j) (point (2*a) (j+1)) ≠ 0 := by
    by_cases hj' : j % 2 = 0
    · simp [planeSide, planeDet, point, ray, upper, hj', show (j+1)%2 ≠ 0 by omega,
        hs.ne', h₀.ne', h₁.ne']
    · simp [planeSide, planeDet, point, ray, upper, hj', show (j+1)%2 = 0 by omega,
        hs.ne', h₀.ne', h₁.ne']
  rw [he]
  have hf (b c : Plane) : planeSide c (t • b) b = (1-t) * planeSide 0 b c := by
    simp only [planeSide, planeDet, plane_sub_apply, plane_smul_apply, plane_zero_apply]
    ring
  rw [hf]
  exact mul_ne_zero (sub_pos.mpr hlt).ne' h

theorem tile (ha : 2 ≤ a) :
    Tiling (half (2*a)) (fun j : Fin (a-1) => cell (2*a) j.val) := by
  obtain ⟨m,rfl⟩ : ∃ m, a = m+2 := ⟨a-2, by omega⟩
  let n := 2*(m+2)
  rw [← start]
  apply Tiling.peel (m := m) (p := cell n) (R := rest n)
  · intro i hi
    rw [cell, region_flip]
    exact triangle_polygonal (nondegenerate ha (by omega))
  · rw [rest, cell, show point n (m+2) = 0 from finish ha]
  · intro i hi
    obtain ⟨t,he,ht,hlt⟩ := inward ha (by omega : i+2 ≤ m+2)
    have hm : point n (i+2) ∈ segment ℝ (point n i) 0 :=
      ⟨t,1-t,ht,(sub_pos.mpr hlt).le,by ring,by rw [smul_zero, add_zero]; exact he.symm⟩
    rw [rest, split_triangle _ hm, cell, rest, region_cycle (point n (i+1)) (point n (i+2)) 0,
      region_flip (point n (i+2)) 0]
  · intro i hi
    obtain ⟨t,he,ht,hlt⟩ := inward ha (by omega : i+2 ≤ m+2)
    rw [rest, region_cycle (point n (i+2)), region_flip _ 0]
    exact split_separated he ht hlt (nondegenerate ha (by omega))

end RegularDissection.Radii
