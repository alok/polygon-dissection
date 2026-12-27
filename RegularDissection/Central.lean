import RegularDissection.Fan

noncomputable section
open Set Pentagon
open OddFour (alpha root vertex vertex_root polygon)
open OddFour.Triangle (region_polygonal)

namespace RegularDissection

/-- Move the target as a whole, keeping the same prototype. -/
theorem Dissects.move {ι : Type*} {T P : Set Plane} {f : ι → (Plane ≃ᵢ Plane)}
    (d : Dissects T P f) (g : Plane ≃ᵢ Plane) :
    Dissects (g '' T) P (fun i => (f i).trans g) := by
  have eq (i : ι) : (f i).trans g '' P = g.toHomeomorph '' (f i '' P) :=
    (image_image g (f i) P).symm
  refine ⟨d.1, ?_, ?_⟩
  · simp only [eq, ← image_iUnion, d.2.1]
    rfl
  intro i j hne
  rw [eq, eq, ← Homeomorph.image_interior, ← Homeomorph.image_interior]
  exact disjoint_image_of_injective g.injective (d.2.2 hne)

namespace Fan
variable {n : ℕ}

/-- Checking just the next rotation gives the lower ray of the triangle. -/
private theorem lower_ray (hn : 3 ≤ n) (x : Plane)
    (h : spin (⟨1, by omega⟩ : Fin n) x 0 ≤ x 0) :
    -(right n * x 1) ≤ height n * x 0 := by
  have hs := (positive hn).2
  rw [spin, linearRotate_apply_zero, Nat.cast_one, mul_one,
    show 2 * Real.pi / n = 2 * alpha n by unfold alpha; ring,
    Real.cos_two_mul_eq_one_sub, Real.sin_two_mul] at h
  apply le_of_mul_le_mul_left _ hs
  unfold right height
  linarith only [h]

/-- A point in this triangle maximizes the projection onto its axis. -/
theorem maximal (hn : 3 ≤ n) {x : Plane} (hx : x ∈ triangle n) (i : Fin n) :
    spin i x 0 ≤ x 0 := by
  have hlin : IsLinearMap ℝ (fun z : Plane => spin i z 0 - z 0) := by
    constructor
    · intro a b
      simp only [map_add, plane_add_apply]
      ring
    · intro t a
      simp only [map_smul, plane_smul_apply, smul_eq_mul, mul_sub]
  apply sub_nonpos.mp
  refine convexHull_min ?_ (convex_halfSpace_le hlin 0) hx
  intro y hy
  have hf := first_le (spin_frame i (triangle_subset hn (subset_convexHull ℝ _ hy)))
  change spin i y 0 - y 0 ≤ 0
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · simp
  · exact sub_nonpos.mpr hf
  · exact sub_nonpos.mpr hf

variable [NeZero n]

theorem of_maximal (hn : 3 ≤ n) {x : Plane} (hx : x ∈ frame n)
    (h : ∀ i : Fin n, spin i x 0 ≤ x 0) : x ∈ triangle n := by
  refine (mem_triangle hn x).mpr ⟨first_le hx, ?_, lower_ray hn x (h _)⟩
  have hu := lower_ray hn (reflectIsometry x) (by
    rw [← reflectIsometry_apply_zero (spin _ _), reflect_spin, reflectIsometry_involutive,
      reflectIsometry_apply_zero]
    exact h _)
  simpa only [reflectIsometry_apply_one, reflectIsometry_apply_zero, mul_neg, neg_neg] using hu

/-- Equal projections on an open set force equal rotations. -/
private theorem projections {i j : Fin n} {U : Set Plane} (ho : IsOpen U) (hu : U.Nonempty)
    (he : ∀ x ∈ U, spin i x 0 = spin j x 0) : i = j := by
  let p (k : Fin n) := (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).toLinearMap.comp
    (spin k).toLinearEquiv.toLinearMap
  have hp : (p i).toAffineMap = (p j).toAffineMap :=
    AffineMap.ext_on (ho.affineSpan_eq_top hu) (fun x hx => he x hx)
  have hall (x : Plane) : spin i x 0 = spin j x 0 := DFunLike.congr_fun hp x
  have h₀ := hall (complexToPlane 1)
  have h₁ := hall (complexToPlane Complex.I)
  simp only [spin_complex, complexToPlane_apply_zero, mul_one, Complex.mul_I_re, neg_inj]
    at h₀ h₁
  have h : IsPrimitiveRoot (root n) n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  exact Fin.ext (h.pow_inj i.isLt j.isLt (Complex.ext h₀ h₁))

theorem dissect (hn : 3 ≤ n) :
    Dissects (frame n) (triangle n) (fun i : Fin n => (spin i).toIsometryEquiv) := by
  refine ⟨region_polygonal (orientation hn), Subset.antisymm ?_ ?_, ?_⟩
  · apply iUnion_subset
    rintro i _ ⟨x, hx, rfl⟩
    exact spin_frame i (triangle_subset hn hx)
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
      (fun i : Fin n => spin i x 0) Finset.univ_nonempty
    refine mem_iUnion.mpr ⟨-i, spin i x, of_maximal hn (spin_frame i hx) ?_, spin_neg_spin i x⟩
    intro j
    rw [← spin_add]
    exact hi _ (Finset.mem_univ _)
  · have compare (i j : Fin n) (x : Plane) (hx : x ∈ (spin i).toIsometryEquiv '' triangle n) :
        spin (-j) x 0 ≤ spin (-i) x 0 := by
      obtain ⟨y, hy, rfl⟩ := hx
      change spin (-j) (spin i y) 0 ≤ spin (-i) (spin i y) 0
      rw [spin_neg_spin, ← spin_add]
      exact maximal hn hy _
    intro i j hij
    apply Set.disjoint_iff_inter_eq_empty.mpr
    by_contra hne
    apply hij
    apply neg_injective
    refine projections (isOpen_interior.inter isOpen_interior) (Set.ne_empty_iff_nonempty.mp hne) ?_
    intro x hx
    exact le_antisymm (compare j i x (interior_subset hx.2)) (compare i j x (interior_subset hx.1))

end Fan

open Fan
variable {n : ℕ}

/-- Rotate a sector into the original coordinates of the regular polygon. -/
def position (i : Fin n) : Plane ≃ᵢ Plane :=
  (spin i).toIsometryEquiv.trans (linearRotate (-alpha n)).toIsometryEquiv.symm

theorem central_triangles (hn : 3 ≤ n) : Dissects (polygon n) (triangle n) (@position n) := by
  let _ : NeZero n := ⟨by omega⟩
  let f := (linearRotate (-alpha n)).toIsometryEquiv
  have h : f.symm '' frame n = polygon n := by
    change f.symm '' (f '' polygon n) = _
    rw [image_image]
    simp
  rw [← h]
  exact (dissect hn).move f.symm

theorem central_parts (hn : 3 ≤ n) : CanDissect n n :=
  (central_triangles hn).canDissect (Fintype.card_fin _)

theorem four_times_sides (hn : 3 ≤ n) : CanDissect n (4 * n) := by
  simpa only [pow_one, mul_comm n] using
    (central_triangles hn).triangular_refinement (orientation hn) 1

end RegularDissection
