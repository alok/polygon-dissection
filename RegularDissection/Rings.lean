import RegularDissection.Rhombi

/-! Pair the triangles in each radial layer, along the appropriate reflection axis. -/
noncomputable section
open Set Pentagon

namespace RegularDissection.Radii
open Fan
variable {n a : ℕ} [NeZero n]

private def paired (hn : 3 ≤ n) (k : ℕ) :
    (Fin n × Fin k) × Bool ≃ (Fin n × Bool) × Fin k where
  toFun p := ((p.1.1 + if p.2 then axis hn p.1.2.val else 0, p.2), p.1.2)
  invFun p := ((p.1.1 - if p.1.2 then axis hn p.2.val else 0, p.2), p.1.2)
  left_inv := by rintro ⟨⟨i,j⟩,b⟩; simp
  right_inv := by rintro ⟨⟨i,b⟩,j⟩; simp

private theorem pair (hn : 3 ≤ n) (i : Fin n) (j : ℕ) :
    (⋃ b : Bool, ((mirror b).trans
      (spin (i + if b then axis hn j else 0)).toIsometryEquiv) '' cell n j)
      = spin i '' rhombus n j := by
  rw [← reflected_pair hn, image_union, image_image]
  have he : (⋃ b : Bool, ((mirror b).trans
      (spin (i + if b then axis hn j else 0)).toIsometryEquiv) '' cell n j) =
      (spin (i + 0) '' cell n j) ∪
      (fun x => spin (i + axis hn j) (reflectIsometry x)) '' cell n j := by
    ext x
    rw [mem_iUnion, Bool.exists_bool]
    rfl
  rw [he, add_zero]
  simp_rw [spin_add, flip_apply]

theorem rings (ha : 2 ≤ a) :
    Tiling (frame (2*a)) (fun ij : Fin (2*a) × Fin (a-1) =>
      spin ij.1 '' rhombus (2*a) ij.2.val) := by
  let _ : NeZero (2*a) := ⟨by omega⟩
  have hn : 3 ≤ 2*a := by omega
  let g := fun ib : Fin (2*a) × Bool => (mirror ib.2).trans (spin ib.1).toIsometryEquiv
  have d : Dissects (frame (2*a)) (half (2*a)) g := (dissect hn).refine (bisect hn)
  have h := d.tiling.refine (q := fun ib j => g ib '' cell (2*a) (j : Fin (a-1)).val)
    (fun ib => (tile ha).move (g ib))
  have h' := Tiling.group (q := fun ij b => g (paired hn (a-1) (ij,b)).1 ''
    cell (2*a) (paired hn (a-1) (ij,b)).2.val) (h.reindex (paired hn (a-1)))
  convert h' using 1
  funext ij
  exact (pair hn ij.1 ij.2.val).symm

end RegularDissection.Radii
