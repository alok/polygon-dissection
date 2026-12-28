import RegularDissection.CommonMotions

/-! A candidate at a source uses one and the same prototype contribution
for all its secondary positions. The matching may change the order of
those positions and may use different motions at different sources. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Common
open Unified
variable {α β τ I J : Type*} [Fintype α] [Fintype β] [Fintype τ]
    [Fintype I] [Fintype J]
    {F : α → Motion} {G : β → Motion} {T : τ → Motion}
    {u v : Weight} {U : I → Weight} {V : J → Weight}

def Gives (F : α → Motion) (G : β → Motion) (T : τ → Motion) (u v : Weight) :=
  ∃ w, HasRule w ∧ total F w = u ∧ after G T w = v

def Candidate (F : α → Motion) (G : β → Motion) (T : τ → Motion)
    (u : Weight) (v : τ → Weight) :=
  ∃ w, HasRule w ∧ total F w = u ∧ ∀ j, total G (pull (T j) w) = v j

theorem Gives.sum {V : I → Weight} (h : ∀ i, Gives F G T (U i) (V i)) :
    Gives F G T (∑ i, U i) (∑ i, V i) := by
  unfold Gives at h
  choose w hw hu hv using h
  refine ⟨∑ i, w i,HasRule.sum hw,by rw [total_sum]; simp_rw [hu],?_⟩
  have hs (f : Motion) : pull f (∑ i, w i) = ∑ i, pull f (w i) := by
    funext x; simp [pull]
  simp_rw [← hv,after,hs,total_sum]
  exact Finset.sum_comm

theorem allocate (E : I × τ ≃ J)
    (h : ∀ i, Candidate F G T (U i) (fun j => V (E (i,j)))) :
    Gives F G T (∑ i, U i) (∑ j, V j) := by
  rw [← Equiv.sum_comp E V,Fintype.sum_prod_type]
  apply Gives.sum
  intro i
  obtain ⟨w,hw,hu,hv⟩ := h i
  exact ⟨w,hw,hu,by simp_rw [after,hv]⟩

theorem Gives.witness (h : Gives F G T u v) :
    ∃ w, HasRule w ∧ total (family F G T) w = u+v := by
  obtain ⟨w,hw,hu,hv⟩ := h
  exact ⟨w,hw,by rw [count,hu,hv]⟩

theorem Gives.realize {n : ℕ} (h : Gives F G T u v) (hn : 3 ≤ n)
    (he : u+v =ᶠ[residual Plane] mark (Fan.frame n)) :
    CanDissect n (Fintype.card α + Fintype.card τ * Fintype.card β) := by
  obtain ⟨w,hw,hc⟩ := h.witness
  exact weighted_frame (f := family F G T) hn hw (hc ▸ he) (by simp)

theorem Gives.tile {n : ℕ} {p : Weight} (h : Gives F G T u v)
    (he : u+v = dihedralSum n p) : OrbitTiling n (family F G T) p := by
  obtain ⟨w,hw,hc⟩ := h.witness
  exact ⟨w,hw,EventuallyEq.of_eq (hc.trans he)⟩

end RegularDissection.Common
