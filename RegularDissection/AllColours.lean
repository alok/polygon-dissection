import RegularDissection.Palette
import RegularDissection.Repair

/-! One pass through the palette suffices. The result is a single set
with a finite affine rule, counted by four-a whole isometries. -/
noncomputable section
open Pentagon Filter Set
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b) {R : ℕ} {T E : Set Plane} {B : ℝ}

theorem pass (hR : D.Radius R) (he : PlaneRule (· ∈ E))
    (hg : ∀ᶠ p in residual Plane, D.Good R T E p)
    (s : Finset (Plane → Prop)) (hs : ∀ q ∈ s, PlaneRule q ∧ D.Apart R T q) :
    ∃ F : Set Plane, PlaneRule (· ∈ F) ∧ ∀ᶠ p in residual Plane,
      D.Good R T F p ∧ (3 ≤ D.count F p → ∀ q ∈ s, ¬ q p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨E,he,hg.mono fun _ h => ⟨h,by simp⟩⟩
  | @insert q s _ ih =>
    obtain ⟨F,hf,h⟩ := ih (fun i hi => hs _ (Finset.mem_insert_of_mem hi))
    obtain ⟨hq,ha⟩ := hs q (Finset.mem_insert_self _ _)
    refine ⟨D.paint R q F,D.paint_rule R hq hf,?_⟩
    filter_upwards [h,D.simultaneous ha hR (h.mono fun _ hp => hp.1)] with p hp h'
    refine ⟨h'.1,fun hn i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (h'.2 hn).2
    exact hp.2 (h'.2 hn).1 _ hi

theorem repair (hR : D.Radius R) (ht : PlaneRule (· ∈ T)) (hb : ∀ x ∈ T, ‖x‖ ≤ B)
    (he : PlaneRule (· ∈ E)) (hg : ∀ᶠ p in residual Plane, D.Good R T E p) :
    ∃ F : Set Plane, PlaneRule (· ∈ F) ∧ D.count F =ᶠ[residual Plane] mark T := by
  obtain ⟨s,hc,hs⟩ := D.palette R ht hb
  obtain ⟨F,hf,h⟩ := D.pass hR he hg s hs
  refine ⟨F,hf,?_⟩
  filter_upwards [h] with p hp
  obtain ⟨q,hq,hp'⟩ := hc p
  exact hp.1.resolve_right (fun hh => hp.2 hh.1 q hq hp')

theorem dissection (hR : D.Radius R) (ht : PlaneRule (· ∈ T)) (hb : ∀ x ∈ T, ‖x‖ ≤ B)
    (hc : IsCompact T) (hr : closure (interior T) = T) (hn : (interior T).Nonempty)
    (he : PlaneRule (· ∈ E)) (hg : ∀ᶠ p in residual Plane, D.Good R T E p) :
    ∃ P : Set Plane, Dissects T P (fun t => (D.slot t).symm) := by
  obtain ⟨F,hf,h⟩ := D.repair hR ht hb he hg
  refine ⟨_,weighted_dissection hc hr hn (HasRule.mark hf) ?_⟩
  filter_upwards [h] with p hp
  exact (D.count_total F p).symm.trans hp

end RegularDissection.Blocks.Steps
