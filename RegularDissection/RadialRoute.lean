import RegularDissection.RadialSplit

/-! A table is checked by two tests. Every five-point path alternates
horizontal and vertical unit steps, and the concatenation of the paths
is a permutation of the entire triangular array. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Radial
open Residues

structure Walk where
  w : Point
  x : Point
  y : Point
  z : Point
  t : Point

def Walk.points (r : Walk) := [r.w,r.x,r.y,r.z,r.t]

def adjacent (f : Point → Point) (u v : Point) := decide (v = f u ∨ u = f v)

def Walk.valid (r : Walk) :=
  adjacent right r.w r.x && adjacent up r.y r.x &&
    adjacent right r.y r.z && adjacent up r.t r.z

def order (x y : Point) := decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2))

def covers (s : List Walk) (m : ℕ) :=
  s.all Walk.valid && decide ((s.flatMap Walk.points).insertionSort (fun x y => order x y = true) = board m)

theorem covers_perm {s : List Walk} {m : ℕ} (h : covers s m = true) :
    (s.flatMap Walk.points).Perm (board m) := by
  have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact he ▸ (List.perm_insertionSort (fun x y => order x y = true) (s.flatMap Walk.points)).symm

variable {a : ℕ} [NeZero a] {c d : Fin 3} {A v : Plane} {G : Grid} {p : Weight}

theorem along (ha : Even a) (hv : direction a A c v) {f : Point → Point}
    (hf : ∀ z, atPoint G (f z) = v + atPoint G z) {x y : Point}
    (h : adjacent f x y = true) :
    direction a A c (atPoint G y - atPoint G x) := by
  rcases of_decide_eq_true h with rfl|rfl
  · rwa [hf,add_sub_cancel_right]
  rw [hf,show ∀ t : Plane, t - (v + t) = -v by intro; abel]
  exact hv.neg ha

theorem walk_tile (ha : Even a) (hd : direction a A d (reflectLinear A)) (hn : d ≠ 0)
    (hu : direction a A c G.u) (hv : direction a A (c+d) G.v) (hp : HasRule p)
    {r : Walk} (h : r.valid = true) :
    OrbitTiling (a*3) (motions a (cyclic (a*3)) (fun _ : Unit => A)) (cells G p r.points) := by
  simp only [Walk.valid,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := h
  have ht := five hd hn (along ha hu (at_right G) h₀) (along ha hv (at_up G) h₁)
    (along ha hu (at_right G) h₂) (along ha hv (at_up G) h₃) hp
  simpa only [Walk.points,cells_cons,cells_nil,add_zero,add_assoc] using ht

theorem table_tile (ha : Even a) (hd : direction a A d (reflectLinear A)) (hn : d ≠ 0)
    (hu : direction a A c G.u) (hv : direction a A (c+d) G.v) (hp : HasRule p)
    {s : List Walk} {m : ℕ} (h : covers s m = true) :
    OrbitTiling (a*3) (motions a (cyclic (a*3)) (fun _ : Unit => A)) (cells G p (board m)) := by
  rw [← cells_perm G p (covers_perm h)]
  have hs := (Bool.and_eq_true_iff.mp h).1
  clear h
  induction s with
  | nil =>
    exact ⟨0,OddFour.Rule.const (0 < (0 : ℕ)),Filter.EventuallyEq.of_eq (by
      funext x; simp [total,dihedralSum,rotations,reflect])⟩
  | cons r s ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff] at hs
    rw [List.flatMap_cons,cells_append]
    exact (walk_tile ha hd hn hu hv hp hs.1).add (ih hs.2)

end RegularDissection.Radial
