import RegularDissection.InteriorJoin
import RegularDissection.FiveCount

noncomputable section
open Set Pentagon
open OddFour (Polygonal)
open OddFour.Triangle (region_polygonal)
namespace RegularDissection.Glide.Five

theorem interior_face {a b c : ℂ} (h : 0 < side a b c) :
    Polygonal (face a b c) ∧ IsConnected (interior (face a b c)) := by
  have hp : Polygonal (face a b c) := region_polygonal (by rwa [to_side])
  exact ⟨hp, (convex_convexHull ℝ _).interior.isConnected hp.interior_nonempty⟩

theorem attach {S : Set Plane} {a b c d : ℂ} (h : 0 < side a b c)
    (k : 0 < side a c d) (hs : face a b c ⊆ S) (hp : Polygonal S)
    (hi : IsConnected (interior S)) :
    Polygonal (S ∪ face a c d) ∧ IsConnected (interior (S ∪ face a c d)) := by
  obtain ⟨q,hq,hq',he⟩ := common_edge (a := complexToPlane a) (b := complexToPlane b)
    (c := complexToPlane c) (d := complexToPlane d) (by rwa [to_side]) (by rwa [to_side])
  obtain ⟨hk,hc⟩ := interior_face k
  exact ⟨union hp hk, interior_join hp.closure_interior.ge hk.closure_interior.ge hi hc
    (hs hq) hq' (interior_mono (union_subset_union hs (Subset.refl _)) he)⟩

theorem interior_shape {r : ℂ} {u : ℝ} (h : Good r u) :
    IsConnected (interior (shape r u)) := by
  obtain ⟨p,c⟩ := interior_face h.1
  obtain ⟨p',c'⟩ := attach h.1 h.2.1 (Subset.refl _) p c
  exact (attach h.2.1 h.2.2 subset_union_right p' c').2

end RegularDissection.Glide.Five
