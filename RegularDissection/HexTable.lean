import RegularDissection.HexLattice

/-! A single comparison of sorted cell lists verifies the positions,
coverage and multiplicities. No primitive for proof by native code. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Hex
open OddFour (polygon vertex polygon_interior_nonempty polygon_closure_interior)
variable {G : Grid}

def placed (f : List Move) (P : List Code) := f.flatMap (fun g => P.map g.index)

def before (x y : Code) := decide
  (x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 ≤ y.2.2))))

def check (f : List Move) (P : List Code) (n : ℕ) :=
  decide ((placed f P).insertionSort (fun x y => before x y = true) = host n)

theorem total_placed (L : Lattice G) (f : List Move) (P : List Code) :
    total (fun i : Fin f.length => (f.get i).iso L) (tiles G P) = tiles G (placed f P) := by
  induction f with
  | nil => funext x; simp [total,tiles,placed]
  | cons g f ih =>
    have he : tiles G (placed (g::f) P) = tiles G (P.map g.index) + tiles G (placed f P) := by
      simp [placed,tiles]
    rw [he,Move.many,← ih]
    funext x
    rw [total,Pi.add_apply]
    change (∑ i : Fin (f.length+1), tiles G P ((((g::f).get i).iso L).symm x)) = _
    rw [Fin.sum_univ_succ]
    rfl

theorem check_perm {f : List Move} {P : List Code} {n : ℕ} (hc : check f P n = true) :
    (placed f P).Perm (host n) := by
  rw [check,decide_eq_true_eq] at hc
  rw [← hc]
  exact (List.perm_insertionSort (fun x y => before x y = true) _).symm

theorem data {f : List Move} {P : List Code} {n : ℕ} (hn : 0 < n)
    (hc : check f P n = true) : ∃ (G : Grid) (L : Lattice G),
      total (fun i : Fin f.length => (f.get i).iso L) (tiles G P) =ᶠ[residual Plane]
        mark (polygon 6) := by
  obtain ⟨G,⟨L⟩,ht⟩ := coordinates n hn
  refine ⟨G,L,?_⟩
  have hp : tiles G (placed f P) = tiles G (host n) := ((check_perm hc).map _).sum_eq
  rwa [total_placed,hp]

theorem realize {f : List Move} {P : List Code} {n : ℕ} (hn : 0 < n)
    (hc : check f P n = true) : CanDissect 6 f.length := by
  obtain ⟨G,L,h⟩ := data hn hc
  have ht : IsCompact (polygon 6) := (finite_range (vertex 6)).isCompact_convexHull ℝ
  exact (weighted_dissection ht (polygon_closure_interior (by decide))
    (polygon_interior_nonempty (by decide)) (tiles_rule G P) h).canDissect (by simp)

end RegularDissection.Hex
