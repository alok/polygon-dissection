import RegularDissection.RadialLists

/-! An oblique triangle with integer side m is made of two triangular
arrays. The inequality on the fractional parts chooses a mirror half. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Radial

def unitBox (p q : ℝ) := 0 ≤ p ∧ p < 1 ∧ 0 ≤ q ∧ q < 1
def low (p q : ℝ) := unitBox p q ∧ p+q < 1
def high (p q : ℝ) := unitBox p q ∧ 1 ≤ p+q
def strip (m p q : ℝ) := 0 ≤ p ∧ p < 1 ∧ 0 ≤ q ∧ p+q < m
def triangle (m p q : ℝ) := 0 ≤ p ∧ 0 ≤ q ∧ p+q < m

variable (G : Grid)

theorem rules : HasRule (G.selected low) ∧ HasRule (G.selected high) := by
  have h := ((Coordinate.const 0).le G.first).both ((G.first.lt (Coordinate.const 1)).both
    (((Coordinate.const 0).le G.second).both (G.second.lt (Coordinate.const 1))))
  constructor
  · apply G.rule (B := 1)
    · exact h.both ((G.first.add G.second).lt (Coordinate.const 1))
    intro p q hh
    simp only [low,unitBox,mem_Icc] at hh ⊢
    grind
  apply G.rule (B := 1)
  · exact h.both ((Coordinate.const 1).le (G.first.add G.second))
  intro p q hh
  simp only [high,unitBox,mem_Icc] at hh ⊢
  grind

theorem strip_one : G.selected (strip 1) = G.selected low := by
  have he : strip 1 = low := by funext p q; apply propext; unfold strip low unitBox; grind
  rw [he]

theorem strip_next {m : ℝ} (hm : 1 ≤ m) :
    G.selected (strip (m+1)) =
      G.selected low + G.selected high + shift G.v (G.selected (strip m)) := by
  funext x
  simp only [Pi.add_apply,Grid.step_v,Grid.selected_apply]
  split
  · have he (p q : ℝ) : bit (low p q) + bit (high p q) = bit (unitBox p q) := by
      symm
      apply split_bit <;> unfold low high <;> grind
    rw [he]
    apply split_bit <;> simp only [strip,unitBox] <;> grind
  simp

theorem triangle_next (m : ℝ) :
    G.selected (triangle (m+1)) =
      G.selected (strip (m+1)) + shift G.u (G.selected (triangle m)) := by
  funext x
  simp only [Pi.add_apply,Grid.step_u,Grid.selected_apply]
  split
  · apply split_bit <;> simp only [triangle,strip] <;> grind
  simp

end RegularDissection.Radial
