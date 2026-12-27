import RegularDissection.Tiling
import OddFour.Triangle
import Mathlib.Analysis.Convex.Join

/-! Cutting a triangle from a vertex to a point on the opposite side. -/
open Set Pentagon
open OddFour (Polygonal)
open OddFour.Triangle (region region_polygonal)

namespace RegularDissection

theorem triangle_polygonal {a b c : Plane} (h : planeSide a b c ≠ 0) :
    Polygonal (region a b c) := by
  rcases h.lt_or_gt with hn | hp
  · have he : ({a,b,c} : Set Plane) = {b,a,c} := by ext; simp; tauto
    rw [region, he]
    exact region_polygonal (by rw [planeSide_anticomm]; exact neg_pos.mpr hn)
  · exact region_polygonal hp

theorem region_cycle (a b c : Plane) : region a b c = region b c a := by
  unfold region
  congr 1
  ext
  simp
  tauto

theorem region_flip (a b c : Plane) : region a b c = region a c b := by
  unfold region
  congr 1
  ext
  simp
  tauto

private theorem split_segment {b c d : Plane} (h : c ∈ segment ℝ b d) :
    segment ℝ b d = segment ℝ b c ∪ segment ℝ c d := by
  refine Subset.antisymm ?_ (union_subset
    ((convex_segment b d).segment_subset (left_mem_segment ℝ b d) h)
    ((convex_segment b d).segment_subset h (right_mem_segment ℝ b d)))
  rw [← insert_endpoints_openSegment]
  refine insert_subset (mem_union_left _ (left_mem_segment ℝ b c))
    (insert_subset (mem_union_right _ (right_mem_segment ℝ c d)) ?_)
  have hr : c ∈ range (AffineMap.lineMap b d : ℝ → Plane) := by
    rw [segment_eq_image_lineMap] at h
    exact image_subset_range _ _ h
  exact (openSegment_subset_union b d hr).trans (insert_subset
    (mem_union_left _ (right_mem_segment ℝ b c)) (union_subset_union
      (openSegment_subset_segment ℝ _ _) (openSegment_subset_segment ℝ _ _)))

theorem split_triangle (a : Plane) {b c d : Plane} (h : c ∈ segment ℝ b d) :
    region a b d = region a b c ∪ region a c d := by
  simp only [region, ← convexJoin_singleton_segment, split_segment h, convexJoin_union_right]

private theorem nonneg_side {a c b x : Plane} (h : 0 ≤ planeSide a c b)
    (hx : x ∈ region a c b) : 0 ≤ planeSide a c x := by
  refine planeSide_nonneg_on_convexHull a c ?_ x hx
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · rw [planeSide_self_left]
  · rw [planeSide_self_right]
  · exact h

private theorem separated_by_line {a c b d : Plane} (hb : 0 < planeSide a c b)
    (hd : planeSide a c d ≤ 0) :
    Disjoint (interior (region a c b)) (interior (region a c d)) := by
  apply Set.disjoint_iff_inter_eq_empty.mpr
  by_contra h
  apply hb.ne'
  refine side_constant (isOpen_interior.inter isOpen_interior) (ne_empty_iff_nonempty.mp h) ?_ b
  intro x hx
  have ht : region a c d = region c a d := by
    rw [region_cycle a c d, region_flip c d a]
  have h₁ := nonneg_side hb.le (interior_subset hx.1)
  have h₂ := nonneg_side (a := c) (c := a) (b := d)
    (by rw [planeSide_anticomm]; exact neg_nonneg.mpr hd) (ht ▸ interior_subset hx.2)
  rw [planeSide_anticomm] at h₂
  exact le_antisymm (neg_nonneg.mp h₂) h₁

theorem split_separated {a b c : Plane} {t : ℝ} (hc : c = t • b)
    (ht : 0 ≤ t) (hlt : t < 1) (hb : planeSide a c b ≠ 0) :
    Disjoint (interior (region a b c)) (interior (region a c 0)) := by
  rw [region_flip a b c]
  have he : t * planeSide a c b + (1-t) * planeSide a c 0 = 0 := by
    rw [hc]
    simp only [planeSide, planeDet, plane_sub_apply, plane_smul_apply, plane_zero_apply]
    ring
  rcases hb.lt_or_gt with h | h
  · have hd : 0 ≤ planeSide a c 0 := by
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
      linarith [mul_nonpos_of_nonneg_of_nonpos ht h.le]
    have swap (x : Plane) : region a c x = region c a x := by
      rw [region_cycle a c x, region_flip c x a]
    rw [swap b, swap 0]
    exact separated_by_line (by rw [planeSide_anticomm]; exact neg_pos.mpr h)
      (by rw [planeSide_anticomm]; exact neg_nonpos.mpr hd)
  exact separated_by_line h (by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hlt)
    linarith [mul_nonneg ht h.le])

/-- Cut off one triangle at a time. The last remaining region is itself a tile. -/
theorem Tiling.peel {m : ℕ} {p R : ℕ → Set Plane}
    (hp : ∀ i, i ≤ m → Polygonal (p i)) (hlast : R m = p m)
    (hcut : ∀ i, i < m → R i = p i ∪ R (i+1))
    (hsep : ∀ i, i < m → Disjoint (interior (p i)) (interior (R (i+1)))) :
    Tiling (R 0) (fun i : Fin (m+1) => p i.val) := by
  induction m generalizing p R with
  | zero =>
    refine ⟨fun i => hp _ (by omega), ?_, fun i j h => (h (by omega)).elim⟩
    rw [hlast]
    exact Subset.antisymm (iUnion_subset fun i => by
      rw [show i.val = 0 by omega]) (subset_iUnion (fun i : Fin (0+1) => p i.val) (0 : Fin (0+1)))
  | succ m ih =>
    have htail := ih (p := fun i => p (i+1)) (R := fun i => R (i+1))
      (fun i hi => hp _ (by omega)) hlast (fun i hi => hcut _ (by omega))
        (fun i hi => hsep _ (by omega))
    have hs (j : Fin (m+1)) : Disjoint (interior (p 0)) (interior (p (j.val+1))) := by
      have he : p (j.val+1) ⊆ R 1 :=
        htail.cover ▸ subset_iUnion (fun i : Fin (m+1) => p (i.val+1)) j
      exact (hsep 0 (by omega)).mono_right (interior_mono he)
    refine ⟨fun i => hp _ (by omega), ?_, ?_⟩
    · rw [hcut 0 (by omega)]
      apply Subset.antisymm
      · apply iUnion_subset
        intro i
        cases i using Fin.cases with
        | zero => exact subset_union_left
        | succ j =>
          exact (htail.cover ▸ subset_iUnion (fun i : Fin (m+1) => p (i.val+1)) j :
            p (j.val+1) ⊆ R 1).trans subset_union_right
      · refine union_subset (subset_iUnion (fun i : Fin (m+1+1) => p i.val) (0 : Fin (m+1+1))) ?_
        rw [← htail.cover]
        exact iUnion_subset fun j => subset_iUnion (fun i : Fin (m+1+1) => p i.val) j.succ
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hs _
    · exact (hs _).symm
    · exact htail.separated (fun e => hij (congrArg Fin.succ e))

end RegularDissection
