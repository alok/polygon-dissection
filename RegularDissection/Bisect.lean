import RegularDissection.Central
import RegularDissection.Dense

noncomputable section
open Set Pentagon
open OddFour.Triangle (region region_iff region_polygonal)

namespace RegularDissection.Fan
variable {n : ℕ}

def midpoint (n : ℕ) : Plane := !₂[right n, 0]
def half (n : ℕ) := region 0 (midpoint n) (upper n)
def mirror (b : Bool) := if b then reflectIsometry else IsometryEquiv.refl Plane

theorem half_orientation (hn : 3 ≤ n) : 0 < planeSide 0 (midpoint n) (upper n) := by
  simpa [planeSide, planeDet, midpoint, upper] using mul_pos (positive hn).1 (positive hn).2

theorem mem_half (hn : 3 ≤ n) (x : Plane) :
    x ∈ half n ↔ x ∈ triangle n ∧ 0 ≤ x 1 := by
  obtain ⟨hc, hs⟩ := positive hn
  rw [half, region_iff (half_orientation hn), mem_triangle hn]
  have ha : 0 ≤ height n * (right n - x 0) ↔ x 0 ≤ right n :=
    (mul_nonneg_iff_of_pos_left hs).trans sub_nonneg
  have hb := mul_nonneg_iff_of_pos_left hc (b := x 1)
  simp only [planeSide, planeDet, upper, midpoint, plane_sub_apply,
    plane_zero_apply, vec2_zero, vec2_one]
  rw [← ha, ← hb]
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h₀,h₁,_⟩, h₂⟩
    exact ⟨by linarith, by linarith, by linarith⟩

theorem mirror_half (hn : 3 ≤ n) (x : Plane) (b : Bool) :
    x ∈ mirror b '' half n ↔ x ∈ triangle n ∧ (if b then x 1 ≤ 0 else 0 ≤ x 1) := by
  cases b
  · change x ∈ id '' half n ↔ _
    rw [image_id]
    exact mem_half hn x
  · have hm : x ∈ reflectIsometry '' half n ↔ reflectIsometry x ∈ half n := by
      exact ⟨fun ⟨y,hy,e⟩ => by rw [← e, reflectIsometry_involutive]; exact hy,
        fun hx => ⟨_,hx,reflectIsometry_involutive x⟩⟩
    change x ∈ reflectIsometry '' half n ↔ x ∈ triangle n ∧ x 1 ≤ 0
    rw [hm, mem_half hn, mem_triangle hn, mem_triangle hn]
    simp only [reflectIsometry_apply_zero, reflectIsometry_apply_one, mul_neg, neg_neg,
      neg_nonneg]
    tauto

/-- The altitude divides each central triangle into two reflected right triangles. -/
theorem bisect (hn : 3 ≤ n) : Dissects (triangle n) (half n) mirror := by
  have hd : Dense {x : Plane | x 1 ≠ 0} := by
    apply dense_iff_inter_open.mpr
    intro U hu hne
    have hv : (0 : Plane) ≠ !₂[1,0] := by
      intro h
      have h₀ := congrArg (fun x : Plane => x 0) h
      norm_num at h₀
    obtain ⟨x,hx,h⟩ := (open_inter_compl_line_nonempty hu hne hv).2
    exact ⟨x,hx,by simpa [planeSide,planeDet] using h⟩
  refine dissects_of_dense (region_polygonal (half_orientation hn))
    (region_polygonal (orientation hn)).closure_interior hd ?_ ?_
  · intro x _
    simp only [mirror_half hn]
    constructor
    · intro h
      rcases le_total (x 1) 0 with h' | h'
      · exact ⟨true, h, h'⟩
      · exact ⟨false, h, h'⟩
    · exact fun ⟨_,h,_⟩ => h
  · intro x hx b c hb hc
    rw [mirror_half hn] at hb hc
    change x 1 ≠ 0 at hx
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true, ite_true, ite_false] <;>
      exact (hx (by linarith)).elim


private def reverseIndex (ib : Fin n × Bool) : Fin n × Bool :=
  (if ib.2 then -ib.1 else ib.1, ib.2)

private theorem reverseIndex_twice : Function.Involutive (reverseIndex (n := n)) := by
  rintro ⟨i,b⟩
  cases b <;> simp [reverseIndex]

/-- Put the reflection on the outside, so both rows use the same rotations. -/
theorem dihedral [NeZero n] (hn : 3 ≤ n) : Dissects (frame n) (half n)
    (fun ib : Fin n × Bool => (spin ib.1).toIsometryEquiv.trans (mirror ib.2)) := by
  let e : Fin n × Bool ≃ Fin n × Bool :=
    ⟨reverseIndex, reverseIndex, reverseIndex_twice, reverseIndex_twice⟩
  have h := ((dissect hn).refine (bisect hn)).reindex e
  convert h using 1
  funext ⟨i,b⟩
  ext x : 1
  cases b
  · rfl
  · exact reflect_spin i x

end RegularDissection.Fan
