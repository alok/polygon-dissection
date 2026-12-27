import RegularDissection.RadialSeeds

noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Radial
variable (G : Grid)

theorem strip_array (m : ℕ) :
    G.selected (strip (↑m+1)) = cells G (G.selected low) (column (m+1)) +
      cells G (G.selected high) (column m) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_add,strip_one,cells_column,column,cells_nil,cells_nil,
      show shift G.v 0 = 0 from rfl,add_zero,add_zero]
  | succ m ih =>
    rw [Nat.cast_succ,strip_next G (by simp),ih,shift_add,
      cells_column G _ (m+1),cells_column G (G.selected high) m]
    ac_rfl

theorem triangle_array (m : ℕ) :
    G.selected (triangle (↑m+1)) = cells G (G.selected low) (board (m+1)) +
      cells G (G.selected high) (board m) := by
  induction m with
  | zero =>
    have he : triangle 1 = low := by
      funext p q
      apply propext
      unfold triangle low unitBox
      grind
    rw [Nat.cast_zero,zero_add,he,cells_board,cells_column,column,board,cells_nil,cells_nil,
      show shift G.u 0 = 0 from rfl,show shift G.v 0 = 0 from rfl]
    simp
  | succ m ih =>
    rw [triangle_next,strip_array,Nat.cast_succ,ih,shift_add,
      cells_board G _ (m+1),cells_board G (G.selected high) m]
    ac_rfl

end RegularDissection.Radial
