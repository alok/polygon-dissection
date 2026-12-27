import RegularDissection.RadialSplit
import RegularDissection.Oblique

/-! Any oriented edge of the regular polygon gives the same two
coordinates, with the axis through its midpoint exchanging the two. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Radial
open Fan
variable {n : ℕ}

theorem upper_lower (n : ℕ) : reflectLinear (Fan.lower n) = Fan.upper n := by
  change reflectIsometry _ = _
  apply Pentagon.Plane.ext <;> simp [Fan.lower,Fan.upper]

theorem common_step (hn : 3 ≤ n) [NeZero n] :
    spin (1 : Fin n) (Fan.lower n) = Fan.upper n := by
  have he : (1 : Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have ht : 2 * Real.pi / n = 2 * OddFour.alpha n := by unfold OddFour.alpha; ring
  have hl : Fan.lower n = linearRotate (-OddFour.alpha n) !₂[1,0] := by
    apply Pentagon.Plane.ext <;> simp [Fan.lower,Fan.right,Fan.height]
  rw [spin,he,Nat.cast_one,mul_one,ht,hl,linearRotate_add,
    show 2 * OddFour.alpha n + -OddFour.alpha n = OddFour.alpha n by ring]
  apply Pentagon.Plane.ext <;> simp [Fan.upper,Fan.right,Fan.height]

theorem det_positive (hn : 3 ≤ n) : 0 < planeDet (Fan.lower n) (Fan.upper n) := by
  simpa only [planeSide,sub_zero] using Fan.orientation hn

def fanGrid (hn : 3 ≤ n) (m : ℝ) (hm : 0 < m) :=
  (Grid.oblique (det_positive hn)).finer 0 hm

theorem fan_swap (hn : 3 ≤ n) [NeZero n] {m : ℝ} (hm : 0 < m) :
    (fanGrid hn m hm).Swaps (0 : Fin n) := by
  apply Grid.finer_swaps
  exact Grid.oblique_swap _ _ ((spin_zero _).trans (upper_lower n))

theorem fan_region (hn : 3 ≤ n) {m : ℝ} (hm : 0 < m) :
    mark ((fanGrid hn m hm).region (triangle m)) =ᶠ[residual Plane] mark (Fan.triangle n) := by
  have hd := det_positive hn
  have hv := (positive hn).2
  filter_upwards [Coordinate.x.avoid ⟨0,!₂[1,0],by simp⟩ (Fan.right n)] with x hx
  have he : x ∈ (fanGrid hn m hm).region (triangle m) ↔ x ∈ Fan.triangle n := by
    rw [mem_triangle hn x]
    simp only [fanGrid,Grid.region,Grid.finer,Grid.oblique,mem_ofPred_eq,triangle,
      sub_zero,mul_nonneg_iff_of_pos_left hm,le_div_iff₀ hd,zero_mul,
      ← mul_add,mul_lt_iff_lt_one_right hm,← add_div,div_lt_one hd]
    have h : x 0 < Fan.right n ↔ x 0 ≤ Fan.right n := lt_iff_le_and_ne.trans (and_iff_left hx)
    have hxv : x 0 < Fan.right n ↔ x 0 * height n < Fan.right n * height n :=
      (mul_lt_mul_iff_left₀ hv).symm
    rw [← h,hxv]
    simp only [planeDet,Fan.lower,Fan.upper,plane_vec_zero,plane_vec_one]
    constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
  by_cases hx' : x ∈ Fan.triangle n
  · rw [mark_apply,mark_apply,ite_eq_left (he.mpr hx'),ite_eq_left hx']
  rw [mark_apply,mark_apply,ite_eq_right (mt he.mp hx'),ite_eq_right hx']

end RegularDissection.Radial
