import RegularDissection.ResidueFive
import RegularDissection.ResidueFour
import RegularDissection.WideGrid

/-! Finite triangular arrays. Addition of their translated cells is exact
even on seams. A permutation of a list suffices as a coverage certificate. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Radial

abbrev Point := ℕ × ℕ
def right (z : Point) : Point := (z.1+1,z.2)
def up (z : Point) : Point := (z.1,z.2+1)

def column : ℕ → List Point
  | 0 => []
  | m+1 => (0,0) :: (column m).map up

def board : ℕ → List Point
  | 0 => []
  | m+1 => column (m+1) ++ (board m).map right

def atPoint (G : Grid) (z : Point) := z.1 • G.u + z.2 • G.v
def cells (G : Grid) (p : Weight) (s : List Point) :=
  (s.map fun z => shift (atPoint G z) p).sum

variable (G : Grid) (p : Weight)

theorem cells_perm {s t : List Point} (h : s.Perm t) : cells G p s = cells G p t :=
  (h.map _).sum_eq

@[simp] theorem cells_nil : cells G p [] = 0 := rfl
theorem cells_cons (z : Point) (s : List Point) :
    cells G p (z::s) = shift (atPoint G z) p + cells G p s := by
  simp [cells]

theorem cells_append (s t : List Point) :
    cells G p (s++t) = cells G p s + cells G p t := by simp [cells]

theorem cells_map (s : List Point) (f : Point → Point) (u : Plane)
    (h : ∀ z, atPoint G (f z) = u + atPoint G z) :
    cells G p (s.map f) = shift u (cells G p s) := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rw [List.map_cons,cells_cons,cells_cons,ih,h,shift_add]
    congr 1
    funext x
    simp only [shift,sub_add_eq_sub_sub]

theorem at_right (z : Point) : atPoint G (right z) = G.u + atPoint G z := by
  simp only [atPoint,right,add_smul,one_smul]
  abel

theorem at_up (z : Point) : atPoint G (up z) = G.v + atPoint G z := by
  simp only [atPoint,up,add_smul,one_smul]
  abel

theorem cells_column (m : ℕ) :
    cells G p (column (m+1)) = p + shift G.v (cells G p (column m)) := by
  rw [column,cells_cons,cells_map _ _ _ _ _ (at_up G)]
  simp [atPoint,show shift 0 p = p by funext x; simp [shift]]

theorem cells_board (m : ℕ) :
    cells G p (board (m+1)) = cells G p (column (m+1)) + shift G.u (cells G p (board m)) := by
  rw [board,cells_append,cells_map _ _ _ _ _ (at_right G)]

end RegularDissection.Radial
