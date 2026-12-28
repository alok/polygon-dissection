import RegularDissection.CommonEnds

/-! Omit a prescribed part of a region, without signed coefficients.
Parts may themselves be complete orbits.  Only the final sum is
required to be a single cover. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Common
open Unified
variable {α I : Type*} [Fintype α] [Fintype I] {F : α → Motion}
    {u v x y : Weight}

def Omits (F : α → Motion) (u x : Weight) :=
  ∃ w, HasRule w ∧ total F w + x = u

theorem total_add (F : α → Motion) (p q : Weight) :
    total F (p+q) = total F p + total F q := by
  funext z
  simp [total,Finset.sum_add_distrib]

theorem Omits.sum {U X : I → Weight} (h : ∀ i, Omits F (U i) (X i)) :
    Omits F (∑ i, U i) (∑ i, X i) := by
  unfold Omits at h
  choose w hw he using h
  exact ⟨∑ i, w i,HasRule.sum hw,by rw [total_sum,← Finset.sum_add_distrib]; simp_rw [he]⟩

/-- Glue through x. Every admissible omission on either side remains
admissible in the joined region, in particular the joint itself. -/
theorem Omits.join (h : Omits F u x) (k : Omits F v x) :
    ∃ t, t + x = u + v ∧ ∀ z, Omits F u z ∨ Omits F v z → Omits F t z := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  have he : u + total F q = total F p + v := by rw [← ep,← eq]; ac_rfl
  refine ⟨u + total F q,by rw [add_assoc,eq],?_⟩
  rintro z (⟨w,hw,ew⟩|⟨w,hw,ew⟩)
  · refine ⟨w+q,hw.add hq,?_⟩
    rw [total_add,← ew]
    ac_rfl
  refine ⟨p+w,hp.add hw,?_⟩
  rw [total_add,add_assoc,ew,he]

theorem Omits.complete {n : ℕ} (h : Omits F u x) (hn : 3 ≤ n)
    (he : u =ᶠ[residual Plane] mark (Fan.frame n))
    {p : Weight} (hp : HasRule p) (hx : total F p = x) : CanDissect n (Fintype.card α) := by
  obtain ⟨w,hw,ew⟩ := h
  apply weighted_frame (f := F) hn (hw.add hp) _ rfl
  rwa [total_add,hx,ew]

end RegularDissection.Common
