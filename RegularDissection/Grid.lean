import RegularDissection.AffineTests
import RegularDissection.Triples

/-! Work in oblique coordinates. Both unit steps preserve the order of
the two fractional parts, while interchanging the axes reverses it. -/

noncomputable section
open Set Pentagon Filter
open OddFour (Rule)
open scoped Classical

namespace RegularDissection

def bit (p : Prop) : ℕ := if p then 1 else 0

theorem split_bit {p q r : Prop} (h : p ↔ q ∨ r) (he : ¬(q ∧ r)) :
    bit p = bit q + bit r := by
  unfold bit
  split_ifs <;> simp_all

structure Grid where
  p : Plane → ℝ
  q : Plane → ℝ
  u : Plane
  v : Plane
  first : Coordinate p
  second : Coordinate q
  along : ∀ x, p (x-u) = p x - 1 ∧ q (x-u) = q x
  across : ∀ x, p (x-v) = p x ∧ q (x-v) = q x - 1

namespace Grid
variable (G : Grid) (R : ℝ → ℝ → Prop) {n : ℕ}

def region : Set Plane := {x | R (G.p x) (G.q x)}

def selected : Weight :=
  mark {x ∈ G.region R | Int.fract (G.p x) < Int.fract (G.q x)}

theorem rule {B : ℝ} (hr : Rule fun z => R (G.p (complexToPlane z)) (G.q (complexToPlane z)))
    (hb : ∀ p q, R p q → p ∈ Icc 0 B ∧ q ∈ Icc 0 B) :
    HasRule (G.selected R) :=
  G.first.select G.second (U := G.region R) hr (fun _ h => hb _ _ h)

theorem different :
    ∀ᶠ x in residual Plane, Int.fract (G.p x) ≠ Int.fract (G.q x) := by
  apply G.first.different_fract G.second
  refine ⟨0, 0-G.u, ?_⟩
  rw [(G.along _).1,(G.along _).2]
  linarith

theorem selected_apply (x : Plane) :
    G.selected R x =
    if Int.fract (G.p x) < Int.fract (G.q x) then bit (R (G.p x) (G.q x)) else 0 := by
  simp only [selected, region, mark_apply, mem_ofPred_eq, bit]
  split_ifs <;> simp_all

theorem step_u (x : Plane) :
    shift G.u (G.selected R) x =
    if Int.fract (G.p x) < Int.fract (G.q x) then bit (R (G.p x-1) (G.q x)) else 0 := by
  rw [shift, selected_apply, (G.along x).1, (G.along x).2, Int.fract_sub_one]

theorem step_v (x : Plane) :
    shift G.v (G.selected R) x =
    if Int.fract (G.p x) < Int.fract (G.q x) then bit (R (G.p x) (G.q x-1)) else 0 := by
  rw [shift, selected_apply, (G.across x).1, (G.across x).2, Int.fract_sub_one]

theorem twice_v (x : Plane) :
    shift ((2 : ℝ) • G.v) (G.selected R) x =
    if Int.fract (G.p x) < Int.fract (G.q x) then bit (R (G.p x) (G.q x-2)) else 0 := by
  rw [shift, selected_apply, two_smul, ← sub_sub, (G.across _).1, (G.across _).2,
      (G.across x).1, (G.across x).2, Int.fract_sub_one, Int.fract_sub_one]
  rw [show G.q x-1-1 = G.q x-2 by ring]

/-- Keep one entire lattice coset from each reflected pair of cosets. -/
theorem unfold_selected (i : Fin n)
    (hs : ∀ p q, R p q ↔ R q p)
    (h : ∀ x, G.p (spin i (reflectIsometry x)) = G.q x ∧
      G.q (spin i (reflectIsometry x)) = G.p x) :
    G.selected R + reflect (turn i (G.selected R)) =ᶠ[residual Plane] mark (G.region R) := by
  filter_upwards [G.different] with x hx
  rw [Pi.add_apply, reflect, turn, selected_apply, selected_apply, (h x).1, (h x).2, hs (G.q x)]
  change _ = bit (R (G.p x) (G.q x))
  rcases lt_or_gt_of_ne hx with h|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

end Grid
end RegularDissection
