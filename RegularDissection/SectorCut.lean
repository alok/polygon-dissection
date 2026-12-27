import RegularDissection.Cut

/-! Convert the three oblique pieces to the original right triangle. -/
noncomputable section
open Set Pentagon Filter

namespace RegularDissection.Grid
open Fan
variable {u v : Plane} {n : ℕ}

theorem near_vertex (hd : 0 < planeDet u v) (x : Plane) :
    x ∈ trapezoid u 0 0 ↔
      0 ≤ x 0 ∧ x 0 < 3*u 0 ∧ 0 ≤ x 1 ∧ (oblique hd).q x ≤ 0 := by
  simp only [trapezoid, mem_ofPred_eq, zero_add, zero_mul, sub_zero, oblique,
    div_le_iff₀ hd]
  unfold planeDet
  rw [sub_nonpos]

theorem far_vertex (hd : 0 < planeDet u v) (hv : 0 < v 1) (x : Plane) :
    x ∈ trapezoid v (3*u 0) (3*u 1/v 1) ↔
      3*u 0 ≤ x 0 ∧ x 0 < 3*u 0+3*v 0 ∧ 0 ≤ x 1 ∧ 3 ≤ (oblique hd).p x := by
  simp only [trapezoid, mem_ofPred_eq, div_mul_cancel₀ _ hv.ne', oblique, le_div_iff₀ hd]
  unfold planeDet
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

theorem sector (hd : 0 < planeDet u v) (hn : 3 ≤ n)
    (hr : right n = 3*(u 0+v 0)) (hh : height n = 3*(u 1+v 1)) (x : Plane) :
    x ∈ Fan.half n ↔
      0 ≤ x 1 ∧ x 0 ≤ 3*(u 0+v 0) ∧ (oblique hd).q x ≤ (oblique hd).p x := by
  have hc := (positive hn).1
  have hq : (oblique hd).q x ≤ (oblique hd).p x ↔
      right n * x 1 ≤ height n * x 0 := by
    simp only [oblique, div_le_div_iff_of_pos_right hd, hr, hh]
    unfold planeDet
    constructor <;> intro h <;> linarith
  rw [mem_half hn, mem_triangle hn, hq, ← hr]
  constructor
  · exact fun h => ⟨h.2,h.1.1,h.1.2.1⟩
  rintro ⟨hy,hx,he⟩
  exact ⟨⟨hx,he,by linarith [mul_nonneg hc.le hy]⟩,hy⟩

theorem sector_cut (hn : 3 ≤ n) (ha : 0 < u 0) (hb : 0 < u 1)
    (hc : 0 ≤ v 0) (hd : 0 < v 1) (he : 0 < planeDet u v)
    (hr : right n = 3*(u 0+v 0)) (hh : height n = 3*(u 1+v 1)) :
    mark (trapezoid u 0 0) + mark (trapezoid v (3*u 0) (3*u 1/v 1)) +
      mark ((oblique he).half square) =ᶠ[residual Plane] mark (Fan.half n) := by
  let G := oblique he
  have hx : ∀ᶠ x in residual Plane, x 0 ≠ 3*(u 0 + v 0) :=
    Coordinate.x.avoid ⟨0,!₂[1,0],by simp⟩ _
  have hq : ∀ᶠ x in residual Plane, G.q x ≠ 0 :=
    G.second.avoid ⟨0,0-G.v,by rw [(G.across 0).2]; linarith⟩ 0
  filter_upwards [hx,hq] with x h₁ h₂
  have hv := represent he x
  have x₀ : x 0 = u 0 * G.p x + v 0 * G.q x := by
    exact (congrArg (fun y : Plane => y 0) hv).symm.trans
      (by simp only [plane_add_apply,plane_smul_apply]; rw [mul_comm, mul_comm _ (v 0)])
  have x₁ : x 1 = u 1 * G.p x + v 1 * G.q x := by
    exact (congrArg (fun y : Plane => y 1) hv).symm.trans
      (by simp only [plane_add_apply,plane_smul_apply]; rw [mul_comm, mul_comm _ (v 1)])
  change bit (x ∈ trapezoid u 0 0) + bit (x ∈ trapezoid v (3*u 0) (3*u 1/v 1)) +
    bit (x ∈ G.half square) = bit (x ∈ Fan.half n)
  rw [near_vertex he, far_vertex he hd, sector he hn hr hh]
  exact cut_bits ha hb hc hd he x₀ x₁ h₁ h₂

end RegularDissection.Grid
