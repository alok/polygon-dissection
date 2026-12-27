import RegularDissection.Multiplicity

/-! Affine coordinates. Integer grid lines can all be excluded from the
test set. On a bounded region even a comparison of fractional parts is a
finite affine rule. -/

noncomputable section
open Set Pentagon Filter
open OddFour (Rule Form)
open scoped Classical

namespace RegularDissection

def Coordinate (p : Plane → ℝ) := Form (fun z => p (complexToPlane z))

namespace Coordinate

variable {p q : Plane → ℝ}

theorem x : Coordinate (fun x => x 0) := Form.re
theorem y : Coordinate (fun x => x 1) := Form.im
theorem const (a : ℝ) : Coordinate (fun _ => a) := Form.const a

theorem add (hp : Coordinate p) (hq : Coordinate q) :
    Coordinate (fun x => p x + q x) := Form.add hp hq

theorem sub (hp : Coordinate p) (hq : Coordinate q) :
    Coordinate (fun x => p x - q x) := Form.sub hp hq

theorem scale (a : ℝ) (hp : Coordinate p) :
    Coordinate (fun x => a * p x) := Form.scale a hp

theorem div (hp : Coordinate p) (a : ℝ) :
    Coordinate (fun x => p x / a) := by
  simp_rw [div_eq_inv_mul]
  exact hp.scale _

theorem le (hp : Coordinate p) (hq : Coordinate q) :
    Rule fun z => p (complexToPlane z) ≤ q (complexToPlane z) := Rule.le hp hq

theorem lt (hp : Coordinate p) (hq : Coordinate q) :
    Rule fun z => p (complexToPlane z) < q (complexToPlane z) :=
  (Rule.lt (Form.sub hq hp)).congr fun _ => sub_pos

theorem avoid (hp : Coordinate p) (h : ∃ x y, p x ≠ p y) (t : ℝ) :
    ∀ᶠ x in residual Plane, p x ≠ t := by
  obtain ⟨a,b,c,he⟩ := hp
  let v : Plane := !₂[b,-a]
  have hx (u : Plane) : p u = planeSide 0 v u + c := by
    obtain ⟨z,rfl⟩ := complexToPlane.surjective u
    refine (he z).trans ?_
    simp [planeSide,planeDet,v]
    ring
  have hc : Continuous p := by
    rw [show p = fun u => planeSide 0 v u + c from funext hx]
    exact (continuous_planeSide 0 v).add continuous_const
  refine residual_of_dense_open (isOpen_ne_fun hc continuous_const) ?_
  apply dense_iff_inter_open.mpr
  intro U ho hU
  by_contra hu
  have hall : ∀ u, planeSide 0 v u = t-c := by
    apply side_constant ho hU
    intro u hu'
    have hpt : p u = t := by
      by_contra h'
      exact hu ⟨u,hu',h'⟩
    linarith [hx u]
  obtain ⟨x,y,hxy⟩ := h
  exact hxy (by rw [hx, hx, hall, hall])

theorem different_fract (hp : Coordinate p) (hq : Coordinate q)
    (h : ∃ x y, p x - q x ≠ p y - q y) :
    ∀ᶠ x in residual Plane, Int.fract (p x) ≠ Int.fract (q x) := by
  have he : ∀ᶠ x in residual Plane, ∀ k : ℤ, p x - q x ≠ k :=
    eventually_countable_forall.mpr fun k => (hp.sub hq).avoid h k
  filter_upwards [he] with x hx
  intro e
  apply hx (⌊p x⌋ - ⌊q x⌋)
  rw [Int.cast_sub]
  unfold Int.fract at e
  linarith

private theorem bounded_floor {x B : ℝ} (hx : 0 ≤ x) (hu : x ≤ B) :
    ⌊x⌋ ∈ Icc 0 ⌊B⌋ := ⟨Int.floor_nonneg.mpr hx, Int.floor_mono hu⟩

private theorem floor_rule (hp : Coordinate p) (i : ℤ) :
    Rule fun z => ⌊p (complexToPlane z)⌋ = i :=
  (((const (i : ℝ)).le hp).both (hp.lt (const (i+1 : ℝ)))).congr fun _ => Int.floor_eq_iff.symm

theorem select {U : Set Plane} {B : ℝ} (hp : Coordinate p) (hq : Coordinate q)
    (hr : Rule (fun z => complexToPlane z ∈ U))
    (hb : ∀ x ∈ U, p x ∈ Icc 0 B ∧ q x ∈ Icc 0 B) :
    HasRule (mark {x ∈ U | Int.fract (p x) < Int.fract (q x)}) := by
  let I := ↥(Icc 0 ⌊B⌋)
  have test (i j : I) : Rule fun z =>
      ⌊p (complexToPlane z)⌋ = i.val ∧ ⌊q (complexToPlane z)⌋ = j.val ∧
      p (complexToPlane z) - i.val < q (complexToPlane z) - j.val :=
    (hp.floor_rule i.val).both ((hq.floor_rule j.val).both
      ((hp.sub (const _)).lt (hq.sub (const _))))
  apply HasRule.mark
  apply (hr.both (Rule.some_index fun i : I => Rule.some_index (test i))).congr
  intro z
  constructor
  · rintro ⟨hz,i,j,hi,hj,hij⟩
    exact ⟨hz,by unfold Int.fract; rwa [hi,hj]⟩
  rintro ⟨hz,hlt⟩
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hb _ hz
  exact ⟨hz,⟨_,bounded_floor a b⟩,⟨_,bounded_floor c d⟩,rfl,rfl,hlt⟩

end Coordinate
end RegularDissection
