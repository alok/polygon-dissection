import OddFour.Vertices

/-! Rotations of the regular polygon, indexed by its vertices. -/

noncomputable section
open Set Pentagon
open OddFour (vertex polygon root root_pow vertex_root rotate_mem alpha)

namespace RegularDissection
variable {n : ℕ}

/-- Rotation through the angle from vertex zero to vertex `i`. -/
def spin (i : Fin n) : Plane ≃ₗᵢ[ℝ] Plane :=
  linearRotate (2 * Real.pi * (i.val : ℝ) / n)

theorem spin_complex (i : Fin n) (z : ℂ) :
    spin i (complexToPlane z) = complexToPlane (root n ^ i.val * z) := by
  rw [spin, linearRotate_complex, root_pow]

theorem spin_mem {x : Plane} (i : Fin n) (hx : x ∈ polygon n) : spin i x ∈ polygon n := by
  apply rotate_mem hx
  rw [← root_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have h : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n i.pos.ne'
  rw [h.pow_eq_one, one_pow]

theorem spin_commute (i : Fin n) (t : ℝ) (x : Plane) :
    spin i (linearRotate t x) = linearRotate t (spin i x) := by
  rw [spin, linearRotate_add, linearRotate_add, add_comm]

theorem zero_mem_polygon (hn : 3 ≤ n) : (0 : Plane) ∈ polygon n := by
  have hn' : 0 < n := by omega
  have h : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n hn'.ne'
  have hs : ∑ i : Fin n, root n ^ i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => root n ^ j)]
    exact h.geom_sum_eq_zero (by omega)
  have hv : ∑ i : Fin n, vertex n i = 0 := by
    simp_rw [vertex_root, ← map_sum, hs, map_zero]
  have hc := Finset.univ.centerMass_mem_convexHull
    (w := fun _ : Fin n => (1 : ℝ)) (z := vertex n) (s := range (vertex n))
    (by simp) (by simpa using hn') (fun i _ => mem_range_self i)
  simpa [Finset.centerMass, hv, polygon] using hc

variable [NeZero n]

@[simp] theorem spin_zero (x : Plane) : spin (0 : Fin n) x = x := by
  obtain ⟨z, rfl⟩ := complexToPlane.surjective x
  rw [spin_complex, Fin.val_zero, pow_zero, one_mul]

theorem spin_add (i j : Fin n) (x : Plane) :
    spin (i + j) x = spin i (spin j x) := by
  have h : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hp (m : ℕ) : root n ^ (m % n) = root n ^ m := by
    have hmod := pow_mod_orderOf (root n) m
    rw [← h.eq_orderOf] at hmod
    exact hmod
  obtain ⟨z, rfl⟩ := complexToPlane.surjective x
  rw [spin_complex, spin_complex, spin_complex, Fin.val_add, hp, pow_add, mul_assoc]

@[simp] theorem spin_neg_spin (i : Fin n) (x : Plane) : spin (-i) (spin i x) = x := by
  rw [← spin_add, neg_add_cancel, spin_zero]

@[simp] theorem spin_spin_neg (i : Fin n) (x : Plane) : spin i (spin (-i) x) = x := by
  rw [← spin_add, add_neg_cancel, spin_zero]

theorem reflect_spin (i : Fin n) (x : Plane) :
    reflectIsometry (spin i x) = spin (-i) (reflectIsometry x) := by
  apply (spin i).injective
  rw [spin_spin_neg]
  apply Pentagon.Plane.ext <;> simp only [spin, linearRotate_apply_zero,
    linearRotate_apply_one, reflectIsometry_apply_zero, reflectIsometry_apply_one]
  · linear_combination (x 0) * Real.sin_sq_add_cos_sq (2 * Real.pi * (i.val : ℝ) / n)
  · linear_combination -(x 1) * Real.sin_sq_add_cos_sq (2 * Real.pi * (i.val : ℝ) / n)

end RegularDissection
