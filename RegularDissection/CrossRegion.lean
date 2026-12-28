import RegularDissection.CrossTriangle
import RegularDissection.AffineTests

noncomputable section
open Set Pentagon Filter
open OddFour.Triangle (region region_iff)
namespace RegularDissection.Glide

def side (a b z : ℂ) := area (a-z) (b-z)
def face (a b c : ℂ) := region (complexToPlane a) (complexToPlane b) (complexToPlane c)
def loop (E : ℂ → ℂ → ℤ) (a b c : ℂ) := E b c + E c a + E a b

theorem to_side (a b z : ℂ) :
    planeSide (complexToPlane a) (complexToPlane b) (complexToPlane z) = side a b z := by
  rw [planeSide_cycle,planeSide_cycle]
  rfl

theorem side_cycle (a b c : ℂ) : side a b c = side b c a := by
  rw [← to_side,← to_side,planeSide_cycle]

theorem outside_line {a b c : ℂ} (h : 0 < side a b c) :
    ∀ᶠ x in residual Plane, side a b (complexToPlane.symm x) ≠ 0 := by
  let A := complexToPlane a
  let B := complexToPlane b
  have hv : Coordinate (planeSide A B) :=
    ((Coordinate.y.sub (.const (A 1))).scale (B 0 - A 0)).sub
      ((Coordinate.x.sub (.const (A 0))).scale (B 1 - A 1))
  have hn : ∃ x y, planeSide A B x ≠ planeSide A B y := by
    refine ⟨complexToPlane c,A,?_⟩
    rw [planeSide_self_left,to_side]
    exact h.ne'
  filter_upwards [hv.avoid hn 0] with x hx
  rw [← to_side,LinearIsometryEquiv.apply_symm_apply]
  exact hx

theorem vertical_test (a : ℂ) :
    ∀ᶠ x in residual Plane, (a-complexToPlane.symm x).re ≠ 0 := by
  have h : ∃ x y : Plane, x 0 ≠ y 0 :=
    ⟨complexToPlane 0,complexToPlane 1,by simp⟩
  filter_upwards [Coordinate.x.avoid h a.re] with x hx
  rw [Complex.sub_re,← complexToPlane_apply_zero (complexToPlane.symm x),
    LinearIsometryEquiv.apply_symm_apply]
  exact sub_ne_zero.mpr (Ne.symm hx)

theorem affine_sum (a b c z : ℂ) :
    side b c z + side c a z + side a b z = side a b c := by
  simp only [side,area,Complex.sub_re,Complex.sub_im]
  ring

theorem triangle_count {a b c : ℂ} (h : 0 < side a b c) :
    ∀ᶠ x in residual Plane, loop (crossing (complexToPlane.symm x)) a b c =
      2 * (mark (face a b c) x:ℤ) := by
  have h₁ := h
  rw [side_cycle] at h₁
  have h₂ := h₁
  rw [side_cycle] at h₂
  filter_upwards [outside_line h,outside_line h₁,outside_line h₂,vertical_test a,
    vertical_test b,vertical_test c] with p hz hx hy ha hb hc
  let z := complexToPlane.symm p
  have ht : 0 < side b c z + side c a z + side a b z := by rwa [affine_sum]
  have hw : (a-z).re*side b c z + (b-z).re*side c a z + (c-z).re*side a b z = 0 := by
    unfold side area
    ring
  have hh := barycentric ha hb hc hx hy hz ht hw
  have hm : p ∈ face a b c ↔ 0 ≤ side b c z ∧ 0 ≤ side c a z ∧ 0 ≤ side a b z := by
    have he : 0 < planeSide (complexToPlane a) (complexToPlane b) (complexToPlane c) := by
      rwa [to_side]
    rw [face,region_iff he,← to_side,← to_side,← to_side]
    simp only [z,LinearIsometryEquiv.apply_symm_apply]
  refine hh.trans ?_
  dsimp only [z] at hm
  rw [mark_apply]
  split <;> norm_num <;> tauto

end RegularDissection.Glide
