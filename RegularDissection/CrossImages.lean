import RegularDissection.CrossRegion

/-! Evaluate a closed three-edge chain after a similarity, allowing
orientation reversal and arbitrary scale. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
open OddFour.Triangle (region_iff)
namespace RegularDissection.Glide
variable {F : ℂ → ℂ} {g : Plane → Plane} {l : ℝ} {a b c : ℂ}

def SideMap (F : ℂ → ℂ) (l : ℝ) :=
  ∀ a b c, side (F a) (F b) (F c) = l * side a b c

theorem side_swap (a b c : ℂ) : side a c b = -side a b c := by
  rw [side_cycle a c,side_cycle a b]
  simp only [side,area]
  ring

theorem face_iff (h : 0 < side a b c) (p : Plane) :
    p ∈ face a b c ↔ 0 ≤ side b c (complexToPlane.symm p) ∧
      0 ≤ side c a (complexToPlane.symm p) ∧ 0 ≤ side a b (complexToPlane.symm p) := by
  have he : 0 < planeSide (complexToPlane a) (complexToPlane b) (complexToPlane c) := by
    rwa [to_side]
  rw [face,region_iff he,← to_side,← to_side,← to_side]
  simp only [LinearIsometryEquiv.apply_symm_apply]

theorem loop_swap {E : ℂ → ℂ → ℤ} (he : ∀ u v, E u v = -E v u) (a b c : ℂ) :
    loop E a c b = -loop E a b c := by
  rw [loop,loop,he c b,he b a,he a c]
  ring

theorem image_count (h : 0 < side a b c) (hf : SideMap F l)
    (hg : ∀ p, F (complexToPlane.symm (g p)) = complexToPlane.symm p)
    (hl : l ≠ 0) :
    ∀ᶠ p in residual Plane, loop (pull F (crossing (complexToPlane.symm p))) a b c =
      sign l * (2 * (mark (face a b c) (g p):ℤ)) := by
  have hi (p : Plane) (v w : ℂ) :
      side (F v) (F w) (complexToPlane.symm p) =
        l * side v w (complexToPlane.symm (g p)) := by
    rw [← hg,hf]
  rcases hl.lt_or_gt with hl|hl
  · have ht : 0 < side (F a) (F c) (F b) := by
      rw [side_swap,hf]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hl h)
    filter_upwards [triangle_count ht] with p hp
    have hm : p ∈ face (F a) (F c) (F b) ↔ g p ∈ face a b c := by
      have hneg (v w : ℂ) : 0 ≤ side (F w) (F v) (complexToPlane.symm p) ↔
          0 ≤ side v w (complexToPlane.symm (g p)) := by
        rw [← side_cycle,side_swap,side_cycle,hi,← neg_mul,
          mul_nonneg_iff_of_pos_left (neg_pos.mpr hl)]
      rw [face_iff ht,face_iff h,hneg,hneg,hneg]
      tauto
    change loop (crossing _) (F a) (F b) (F c) = _
    rw [loop_swap (crossing_reverse _) (F a) (F c) (F b),hp,mark_apply,mark_apply,
      if_congr hm rfl rfl]
    simp only [sign,ite_eq_right (not_lt.mpr hl.le),ite_eq_left hl,neg_one_mul]
  have ht : 0 < side (F a) (F b) (F c) := by rw [hf]; exact mul_pos hl h
  filter_upwards [triangle_count ht] with p hp
  have hm : p ∈ face (F a) (F b) (F c) ↔ g p ∈ face a b c := by
    rw [face_iff ht,face_iff h,hi,hi,hi]
    simp only [mul_nonneg_iff_of_pos_left hl]
  change loop (crossing _) (F a) (F b) (F c) = _
  rw [hp,mark_apply,mark_apply,if_congr hm rfl rfl]
  simp [sign,hl]

end RegularDissection.Glide
