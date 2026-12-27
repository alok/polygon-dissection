import RegularDissection.Scale
import RegularDissection.OrbitCount

/-! Coordinates on the triangle with vertices O, V₀ and (V₀+V₁)/2. -/
noncomputable section
open Set Pentagon Filter
open OddFour (alpha vertex polygon)
namespace RegularDissection.Blocks.Wedge
open Fan
variable {n : ℕ} {s : ℝ}

def A (n : ℕ) := linearRotate (-alpha n)
def radial (n : ℕ) (x : Plane) := A n x 0 / right n
def u (n : ℕ) (x : Plane) := -(A n x 1 / height n)
def v (n : ℕ) (x : Plane) := radial n x - u n x

def K (n : ℕ) (s : ℝ) : Set Plane := {x | 0 ≤ u n x ∧ 0 ≤ v n x ∧ u n x + v n x ≤ s}

@[simp] theorem uv (n : ℕ) (x : Plane) : u n x + v n x = radial n x := by
  unfold v; ring

theorem mem (x : Plane) : x ∈ K n s ↔ 0 ≤ u n x ∧ 0 ≤ v n x ∧ radial n x ≤ s := by
  simp only [K,mem_ofPred_eq,uv]

theorem A_zero (n : ℕ) : A n 0 = 0 := map_zero _

theorem radial_affine (n : ℕ) : Coordinate (radial n) := by
  unfold radial A
  simp only [linearRotate_apply_zero]
  exact ((Coordinate.x.scale (Real.cos (-alpha n))).sub
    (Coordinate.y.scale (Real.sin (-alpha n)))).div (right n)

theorem u_affine (n : ℕ) : Coordinate (u n) := by
  have h := (((Coordinate.x.scale (Real.sin (-alpha n))).add
    (Coordinate.y.scale (Real.cos (-alpha n)))).div (height n)).scale (-1)
  unfold u A
  simpa only [linearRotate_apply_one,neg_one_mul] using h

theorem v_affine (n : ℕ) : Coordinate (v n) := (radial_affine n).sub (u_affine n)

theorem rule (n : ℕ) (s : ℝ) : PlaneRule (· ∈ K n s) := by
  have h := ((Coordinate.const 0).le (u_affine n)).both
    (((Coordinate.const 0).le (v_affine n)).both ((radial_affine n).le (Coordinate.const s)))
  exact h.congr (fun z => (mem (complexToPlane z)).symm)

theorem half_eq (hn : 3 ≤ n) (hs : 0 < s) (x : Plane) :
    x ∈ K n s ↔ reflectLinear (A n (s⁻¹ • x)) ∈ half n := by
  obtain ⟨hc,ht⟩ := positive hn
  have h : 0 ≤ u n x ↔ A n x 1 ≤ 0 := by
    rw [u,neg_nonneg,div_le_iff₀ ht,zero_mul]
  have h' : 0 ≤ v n x ↔ right n * (-A n x 1) ≤ height n * A n x 0 := by
    rw [v,sub_nonneg,radial,u,← neg_div,div_le_div_iff₀ ht hc,mul_comm,mul_comm (height n)]
  rw [mem,h,h',radial,div_le_iff₀ hc,mem_half hn,mem_triangle hn,map_smul]
  change _ ↔ (_ ≤ _ ∧ _ ∧ _) ∧ 0 ≤ reflectIsometry _ 1
  simp only [show ∀ x, reflectLinear x = reflectIsometry x from fun _ => rfl,
    reflectIsometry_apply_one,reflectIsometry_apply_zero,plane_smul_apply]
  rw [← div_eq_inv_mul,← div_eq_inv_mul]
  have e : 0 ≤ -(A n x 1 / s) ↔ A n x 1 ≤ 0 := by
    rw [neg_nonneg,div_le_iff₀ hs,zero_mul]
  rw [e,div_le_iff₀ hs,← neg_div,← mul_div_assoc,← mul_div_assoc,← neg_div,
    div_le_div_iff_of_pos_right hs,div_le_div_iff_of_pos_right hs]
  constructor
  · rintro ⟨hy,hx,hz⟩
    exact ⟨⟨by rwa [mul_comm] at hz,hx,by linarith [mul_nonneg hc.le (neg_nonneg.mpr hy)]⟩,hy⟩
  exact fun h => ⟨h.2,h.1.2.1,by rw [mul_comm]; exact h.1.1⟩

end RegularDissection.Blocks.Wedge
