import RegularDissection.FiveShape
import OddFour.Closure

/-! A chain of triangles has connected interior when successive triangles
lie on opposite sides of a full common edge. No disjointness assumption
on non-successive triangles is needed. -/
noncomputable section
open Set Pentagon Filter Topology
open OddFour.Triangle (region region_iff region_polygonal)
namespace RegularDissection.Glide

theorem interior_join {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hS : S ⊆ closure (interior S)) (hT : T ⊆ closure (interior T))
    (cS : IsConnected (interior S)) (cT : IsConnected (interior T))
    {q : X} (hs : q ∈ S) (ht : q ∈ T) (hq : q ∈ interior (S ∪ T)) :
    IsConnected (interior (S ∪ T)) := by
  have ci {A : Set X} (h : IsConnected A) (ha : q ∈ closure A) :
      IsConnected (insert q A) :=
    h.subset_closure (subset_insert q _) (insert_subset ha subset_closure)
  have h := (ci cS (hS hs)).union (t := insert q (interior T))
    ⟨q,mem_insert _ _,mem_insert _ _⟩ (ci cT (hT ht))
  apply h.subset_closure
  · exact union_subset (insert_subset hq (interior_mono subset_union_left))
      (insert_subset hq (interior_mono subset_union_right))
  · rw [closure_union]
    exact interior_subset.trans (union_subset_union
      (hS.trans (closure_mono (subset_insert _ _)))
      (hT.trans (closure_mono (subset_insert _ _))))

theorem common_edge {a b c d : Plane} (h : 0 < planeSide a b c)
    (k : 0 < planeSide a c d) :
    ∃ q, q ∈ region a b c ∧ q ∈ region a c d ∧
      q ∈ interior (region a b c ∪ region a c d) := by
  let q := (1/2 : ℝ) • (a+c)
  have avg (i j : Plane) : planeSide i j q =
      (planeSide i j a + planeSide i j c) / 2 := by
    simp only [q,planeSide,planeDet,plane_sub_apply,plane_add_apply,plane_smul_apply]
    ring
  have h₁ : 0 < planeSide b c q := by
    rw [avg,planeSide_self_right,← planeSide_cycle a b c]; positivity
  have h₂ : 0 < planeSide a b q := by
    rw [avg,planeSide_self_left]; positivity
  have h₃ : 0 < planeSide c d q := by
    rw [avg,planeSide_self_left,← planeSide_cycle a c d]; positivity
  have h₄ : 0 < planeSide d a q := by
    rw [avg,planeSide_self_right,planeSide_cycle d a c]; positivity
  refine ⟨q,(region_iff h _).mpr ⟨h₁.le,?_,h₂.le⟩,
    (region_iff k _).mpr ⟨h₃.le,h₄.le,?_⟩,?_⟩
  · rw [avg,planeSide_self_right,planeSide_self_left]; norm_num
  · rw [avg,planeSide_self_left,planeSide_self_right]; norm_num
  · have step {i j} (e : 0 < planeSide i j q) :
        ∀ᶠ x in 𝓝 q, 0 < planeSide i j x :=
      (continuous_planeSide i j).continuousAt.eventually (lt_mem_nhds e)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [step h₁,step h₂,step h₃,step h₄] with x hx₁ hx₂ hx₃ hx₄
    rcases le_total 0 (planeSide a c x) with h₅|h₅
    · exact Or.inr ((region_iff k _).mpr ⟨hx₃.le,hx₄.le,h₅⟩)
    · exact Or.inl ((region_iff h _).mpr
        ⟨hx₁.le,by rw [planeSide_anticomm a c x]; exact neg_nonneg.mpr h₅,hx₂.le⟩)

end RegularDissection.Glide
