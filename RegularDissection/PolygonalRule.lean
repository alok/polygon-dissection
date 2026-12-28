import RegularDissection.TriangleBasis
import RegularDissection.PlaneRule
import Mathlib.Analysis.Convex.Caratheodory

/-! Every region in the original question has a finite affine decision
rule. Lower-dimensional simplices can be discarded before taking the
finite union, because each input polygon is regular closed. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection

theorem basis_rule {I : Type} [Finite I] (b : AffineBasis I ℝ Plane) :
    PlaneRule (· ∈ convexHull ℝ (range b)) := by
  rw [b.convexHull_eq_nonneg_coord]
  exact PlaneRule.every (p := fun i x => 0 ≤ b.coord i x) fun i =>
    (Coordinate.const 0).le (Tri.affine_coordinate (b.coord i))

theorem hull_rule {s : Set Plane} (h : s.Finite)
    (hc : closure (interior (convexHull ℝ s)) = convexHull ℝ s) :
    PlaneRule (· ∈ convexHull ℝ s) := by
  let J := {t : Finset Plane | (t : Set Plane) ⊆ s ∧ AffineIndependent ℝ ((↑) : t → Plane)}
  have hf : J.Finite := by
    apply (h.toFinset.powerset.finite_toSet).subset
    intro t ht
    apply Finset.mem_powerset.mpr
    intro x hx
    exact h.mem_toFinset.mpr (ht.1 hx)
  let _ : Finite J := hf
  let C := fun i : J => convexHull ℝ (i.val : Set Plane)
  let B := fun i : J => if (interior (C i)).Nonempty then C i else ∅
  have hB (i : J) : IsClosed (B i) := by
    unfold B
    split
    · exact i.val.finite_toSet.isClosed_convexHull ℝ
    exact isClosed_empty
  have hb (i : J) : PlaneRule (· ∈ B i) := by
    unfold B
    split
    next hi =>
      let b : AffineBasis i.val ℝ Plane := ⟨(↑),i.property.2,by
        rw [Subtype.range_coe]
        exact affineSpan_eq_top_of_nonempty_interior hi⟩
      have he : range b = (i.val : Set Plane) := Subtype.range_coe
      simpa only [he] using basis_rule b
    exact OddFour.Rule.const False
  have he (i : J) : ∀ᶠ x in residual Plane, x ∈ C i → x ∈ B i := by
    by_cases hi : (interior (C i)).Nonempty
    · simp [B,hi]
    have hl : IsClosed (C i) := i.val.finite_toSet.isClosed_convexHull ℝ
    have hd := interior_eq_empty_iff_dense_compl.mp (Set.not_nonempty_iff_eq_empty.mp hi)
    filter_upwards [residual_of_dense_open hl.isOpen_compl hd] with x hx
    exact fun hm => (hx hm).elim
  have hg : ∀ᶠ x in residual Plane, ∀ i, x ∈ C i → x ∈ B i := eventually_all.mpr he
  have hs : convexHull ℝ s = ⋃ i, B i := by
    refine Subset.antisymm (OddFour.subset_of_generic
      (dense_of_mem_residual (s := {x | ∀ i, x ∈ C i → x ∈ B i}) hg)
      hc (isClosed_iUnion_of_finite hB) ?_) (iUnion_subset fun i => ?_)
    · intro x hx hx'
      rw [convexHull_eq_union] at hx'
      simp only [mem_iUnion,exists_prop] at hx'
      obtain ⟨t,ht,ha,hm⟩ := hx'
      exact mem_iUnion.mpr ⟨⟨t,ht,ha⟩,hx _ hm⟩
    unfold B
    split
    · exact convexHull_mono i.property.1
    exact empty_subset _
  rw [hs]
  exact (PlaneRule.some hb).congr fun _ => mem_iUnion.symm

theorem polygonal_rule {P : Set Plane} (h : OddFour.Polygonal P) : HasRule (mark P) := by
  obtain ⟨l,_,hl,rfl⟩ := h
  apply HasRule.mark
  let C := fun p : List Plane => convexHull ℝ {x | x ∈ p}
  have hf : {p | p ∈ l}.Finite := l.finite_toSet
  let _ : Finite {p | p ∈ l} := hf
  have hp (p : {p | p ∈ l}) : PlaneRule (· ∈ C p.val) := by
    obtain ⟨_,hc,hn⟩ := hl p.val p.property
    apply hull_rule p.val.finite_toSet
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hn,
      hc.closure_eq]
  exact (PlaneRule.some hp).congr fun x => by simp [C]

end RegularDissection
