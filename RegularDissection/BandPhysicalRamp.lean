import RegularDissection.BandTilt

/-! A horizontal strip with one sloping end, temporarily extended on
either side. All changes now mean finite disjoint planar pavings. -/
noncomputable section
open Set
namespace RegularDissection.Bands

structure Directions (m : ℕ) (D : Set XY) (v : XY) (a : ℝ) : Prop where
  north_mem : north ∈ D
  east_mem : east ∈ D
  slope_mem : v ∈ D
  pos : 0 < v.1
  dir : a*v.1 + v.2 = 0
  unit : v.1 = 1 ∨ a = 1
  transverse : ∃ u ∈ D, 0 < u.1 ∧ ∀ k : ℕ, 0 < k → k < m → ∀ i : ℤ, (k • u).1 ≠ i

variable {m : ℕ} [NeZero m] {D : Set XY} {v : XY} {a : ℝ}
theorem Directions.padded (h : Directions m D v a) (c : ℝ) :
    ∃ k : ℕ, both m D (level (m*k) ++ level (span m)) (level (m*k) ++ ramp a c (span m)) ∧
      both m D (level (span m) ++ level (m*k)) (ramp a c (span m) ++ level (m*k)) := by
  obtain ⟨u,hu,hp,ha⟩ := h.transverse
  let R : System m := ⟨physical m h.north_mem h.east_mem, u,
    ⟨hp,physical_accepts _ _ hu,ha⟩⟩
  have hr : Ramp R v a :=
    ⟨physical_accepts h.north_mem h.east_mem h.slope_mem,h.pos,h.dir,h.unit⟩
  exact R.padded hr c

end RegularDissection.Bands
