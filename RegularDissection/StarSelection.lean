import RegularDissection.StarSeeds

/-! The same two arrays as in Radial, with a different periodic test.
This version permits any nonzero integer frequency. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Stars
open Radial

variable (G : Grid) (k : ℤ)
def select (R : ℝ → ℝ → Prop) : Weight :=
  fun x => if phase G k x < 1/2 then bit (R (G.p x) (G.q x)) else 0

theorem select_apply (R : ℝ → ℝ → Prop) (x : Plane) :
    select G k R x = if phase G k x < 1/2 then bit (R (G.p x) (G.q x)) else 0 := rfl

theorem step_u (R : ℝ → ℝ → Prop) (x : Plane) :
    shift G.u (select G k R) x =
      if phase G k x < 1/2 then bit (R (G.p x-1) (G.q x)) else 0 := by
  rw [shift,select_apply,phase,(G.along x).1,(G.along x).2,
    show (k:ℝ)*(G.p x-1-G.q x) = k*(G.p x-G.q x) - (k:ℝ) by ring, Int.fract_sub_intCast]
  rfl

theorem step_v (R : ℝ → ℝ → Prop) (x : Plane) :
    shift G.v (select G k R) x =
      if phase G k x < 1/2 then bit (R (G.p x) (G.q x-1)) else 0 := by
  rw [shift,select_apply,phase,(G.across x).1,(G.across x).2,
    show (k:ℝ)*(G.p x-(G.q x-1)) = k*(G.p x-G.q x) + (k:ℝ) by ring, Int.fract_add_intCast]
  rfl

theorem strip_one : select G k (strip 1) = select G k low := by
  have he : strip 1 = low := by funext p q; apply propext; unfold strip low unitBox; grind
  rw [he]

theorem strip_next {m : ℝ} (hm : 1 ≤ m) :
    select G k (strip (m+1)) =
      select G k low + select G k high + shift G.v (select G k (strip m)) := by
  funext x
  simp only [Pi.add_apply,step_v,select_apply]
  split
  · have he (p q : ℝ) : bit (low p q) + bit (high p q) = bit (unitBox p q) := by
      symm
      apply split_bit <;> unfold low high <;> grind
    rw [he]
    apply split_bit <;> simp only [strip,unitBox] <;> grind
  simp

theorem triangle_next (m : ℝ) :
    select G k (triangle (m+1)) =
      select G k (strip (m+1)) + shift G.u (select G k (triangle m)) := by
  funext x
  simp only [Pi.add_apply,step_u,select_apply]
  split
  · apply split_bit <;> simp only [triangle,strip] <;> grind
  simp

theorem strip_array (m : ℕ) :
    select G k (strip (↑m+1)) = cells G (select G k low) (column (m+1)) +
      cells G (select G k high) (column m) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_add,strip_one,cells_column,column,cells_nil,cells_nil,
      show shift G.v 0 = 0 from rfl,add_zero,add_zero]
  | succ m ih =>
    rw [Nat.cast_succ,strip_next G k (by simp),ih,shift_add,
      cells_column G _ (m+1),cells_column G (select G k high) m]
    ac_rfl

theorem triangle_array (m : ℕ) :
    select G k (triangle (↑m+1)) = cells G (select G k low) (board (m+1)) +
      cells G (select G k high) (board m) := by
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
      cells_board G _ (m+1),cells_board G (select G k high) m]
    ac_rfl

theorem spread_seed : spread G (seed G k 0 (1/2)) = select G k (triangle 16) := by
  have h₀ : clip (big G) (seed G k 0 (1/2)) = select G k low := by
    funext x
    have hv : 0 ≤ phase G k x := Int.fract_nonneg _
    simp only [clip,big,seed,mark_apply,mem_ofPred_eq,select,low,bit]
    split_ifs <;> grind
  have h₁ : clip (fun x => ¬big G x) (seed G k 0 (1/2)) = select G k high := by
    funext x
    have hv : 0 ≤ phase G k x := Int.fract_nonneg _
    simp only [clip,big,seed,mark_apply,mem_ofPred_eq,select,high,bit]
    split_ifs <;> grind
  rw [spread,h₀,h₁]
  simpa only [row,ite_true,Bool.false_eq_true,ite_false,Nat.cast_ofNat,
    show (15:ℝ)+1 = 16 by norm_num] using (triangle_array G k 15).symm

end RegularDissection.Stars
