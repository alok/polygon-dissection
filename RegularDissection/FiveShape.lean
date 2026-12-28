import RegularDissection.FiveGeometry
import RegularDissection.Group

noncomputable section
open Set Pentagon
open OddFour (Polygonal)
open OddFour.Triangle (region region_polygonal)
namespace RegularDissection.Glide.Five

def shape (r : ℂ) (u : ℝ) :=
  (face (C r u) (B r u) (A r u) ∪ face (C r u) (A r u) 1) ∪ face (C r u) 1 (D r u)

theorem contains (a b c : ℂ) : complexToPlane a ∈ face a b c :=
  subset_convexHull ℝ _ (by simp)

theorem connected (r : ℂ) (u : ℝ) : IsConnected (shape r u) := by
  have h (a b c : ℂ) : IsConnected (face a b c) :=
    (convex_convexHull ℝ _).isConnected ⟨_,contains a b c⟩
  apply IsConnected.union _ (IsConnected.union _ (h _ _ _) (h _ _ _)) (h _ _ _)
  · exact ⟨_,Or.inl (contains _ _ _),contains _ _ _⟩
  · exact ⟨_,contains _ _ _,contains _ _ _⟩

theorem union {s t : Set Plane} (hs : Polygonal s) (ht : Polygonal t) :
    Polygonal (s ∪ t) := by
  let f := fun b : Bool => if b then s else t
  have h : s ∪ t = ⋃ i, f i := by ext; simp [f,or_comm]
  rw [h]
  exact polygonal_union (by rintro (_|_); exact ht; exact hs)

theorem solid {r : ℂ} {u : ℝ} (h₁ : 0 < side (C r u) (B r u) (A r u))
    (h₂ : 0 < side (C r u) (A r u) 1) (h₃ : 0 < side (C r u) 1 (D r u)) :
    Polygonal (shape r u) := by
  have h {a b c : ℂ} (ha : 0 < side a b c) : Polygonal (face a b c) :=
    region_polygonal (by rwa [to_side])
  exact union (union (h h₁) (h h₂)) (h h₃)

end RegularDissection.Glide.Five
