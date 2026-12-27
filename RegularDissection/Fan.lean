import RegularDissection.Rotation
import RegularDissection.Midpoints

/-! Turn the polygon through `-π/n`. The side through the first two vertices is
then vertical. Its central triangle consists of points whose first coordinate
is maximal among all rotations by multiples of `2π/n`. -/

noncomputable section
open Set Pentagon
open OddFour (alpha vertex polygon)
open OddFour.Triangle (region region_iff region_polygonal)

namespace RegularDissection.Fan
variable {n : ℕ}

def right (n : ℕ) := Real.cos (alpha n)
def height (n : ℕ) := Real.sin (alpha n)
def lower (n : ℕ) : Plane := !₂[right n, -height n]
def upper (n : ℕ) : Plane := !₂[right n, height n]
def triangle (n : ℕ) := region 0 (lower n) (upper n)
def frame (n : ℕ) := linearRotate (-alpha n) '' polygon n

theorem positive (hn : 3 ≤ n) : 0 < right n ∧ 0 < height n := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  have h₀ : (0 : ℝ) < n := by linarith
  have ha : 0 < alpha n := div_pos Real.pi_pos h₀
  have hb : alpha n < Real.pi / 2 :=
    (div_lt_iff₀ h₀).mpr (by nlinarith [Real.pi_pos])
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩,
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith)⟩

theorem orientation (hn : 3 ≤ n) : 0 < planeSide 0 (lower n) (upper n) := by
  obtain ⟨hc,hs⟩ := positive hn
  simp only [planeSide, planeDet, sub_zero, lower, upper, plane_vec_zero, plane_vec_one]
  linarith [mul_pos hc hs]

theorem mem_triangle (hn : 3 ≤ n) (x : Plane) :
    x ∈ triangle n ↔ x 0 ≤ right n ∧
      right n * x 1 ≤ height n * x 0 ∧ -(right n * x 1) ≤ height n * x 0 := by
  rw [triangle, region_iff (orientation hn)]
  have hs := (positive hn).2
  simp only [planeSide, planeDet, lower, upper, vec2_zero, vec2_one,
    plane_sub_apply, plane_zero_apply]
  refine and_congr ?_ (and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith))
  have he := mul_nonneg_iff_of_pos_left hs (b := right n - x 0)
  rw [← (show 0 ≤ right n - x 0 ↔ x 0 ≤ right n from sub_nonneg), ← he]
  constructor <;> intro h <;> linarith

private theorem vertex_rotated (i : Fin n) :
    linearRotate (-alpha n) (vertex n i) =
      !₂[Real.cos (2 * i.val * alpha n - alpha n),
         Real.sin (2 * i.val * alpha n - alpha n)] := by
  have he : 2 * (i.val : ℝ) * alpha n = 2 * Real.pi * (i.val : ℝ) / n := by
    unfold alpha
    ring
  apply Pentagon.Plane.ext <;> simp [vertex, he, Real.cos_sub, Real.sin_sub] <;> ring

/-- The supporting half-plane follows at once from
`cos α - cos ((2i-1)α) = 2 sin (iα) sin ((i-1)α)`. -/
private theorem vertex_bound (i : Fin n) :
    linearRotate (-alpha n) (vertex n i) 0 ≤ right n := by
  rw [vertex_rotated, plane_vec_zero, right]
  by_cases h : i.val = 0
  · simp [h]
  have ha : 0 < alpha n := div_pos Real.pi_pos (by exact_mod_cast i.pos)
  have hi : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
  have hh : (i.val : ℝ) * alpha n ≤ Real.pi := by
    have h₀ : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hl : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    rw [alpha, ← mul_div_assoc, div_le_iff₀ h₀, mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right hl Real.pi_pos.le
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) ha.le) hh
  have ht := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (sub_nonneg.mpr hi) ha.le) (by linarith : ((i.val : ℝ) - 1) * alpha n ≤ Real.pi)
  have he := Real.two_mul_sin_mul_sin ((i.val : ℝ) * alpha n) ((i.val - 1 : ℝ) * alpha n)
  rw [show (i.val : ℝ) * alpha n - (i.val - 1 : ℝ) * alpha n = alpha n by ring,
    show (i.val : ℝ) * alpha n + (i.val - 1 : ℝ) * alpha n =
      2 * i.val * alpha n - alpha n by ring] at he
  exact sub_nonneg.mp (he ▸ mul_nonneg (mul_nonneg zero_le_two hs) ht)

theorem first_le {x : Plane} (hx : x ∈ frame n) : x 0 ≤ right n := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hlin : IsLinearMap ℝ (fun z : Plane => linearRotate (-alpha n) z 0) := by
    constructor
    · intro a b
      rw [map_add, plane_add_apply]
    · intro t a
      rw [map_smul, plane_smul_apply, smul_eq_mul]
  exact convexHull_min (range_subset_iff.mpr vertex_bound) (convex_halfSpace_le hlin _) hy

theorem triangle_subset (hn : 3 ≤ n) : triangle n ⊆ frame n := by
  have hc : Convex ℝ (frame n) :=
    (convex_convexHull ℝ (range (vertex n))).linear_image
      (linearRotate (-alpha n)).toLinearEquiv.toLinearMap
  apply convexHull_min _ hc
  rintro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨0, zero_mem_polygon hn, map_zero _⟩
  · refine ⟨vertex n ⟨0, by omega⟩, subset_convexHull ℝ _ (mem_range_self _), ?_⟩
    simp [vertex_rotated, lower, right, height]
  · refine ⟨vertex n ⟨1, by omega⟩, subset_convexHull ℝ _ (mem_range_self _), ?_⟩
    rw [vertex_rotated]
    simp [upper, right, height, two_mul, add_sub_cancel_right]

theorem spin_frame (i : Fin n) {x : Plane} (hx : x ∈ frame n) : spin i x ∈ frame n := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, spin_mem i hy, (spin_commute i _ _).symm⟩

end RegularDissection.Fan
