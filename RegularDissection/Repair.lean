import RegularDissection.Paint

/-! Repair all centres of one colour without damaging already repaired points. -/
noncomputable section
open Pentagon Set Filter
open scoped Classical
namespace RegularDissection.Blocks.Steps
variable {a b : ℕ} [NeZero a] [NeZero b] (D : Steps a b) {R : ℕ}
  {E F T : Set Plane} {q : Plane → Prop} {p : Plane}

def Good (R : ℕ) (T E : Set Plane) (p : Plane) :=
  D.count E p = mark T p ∨
  (3 ≤ D.count E p ∧ Odd (D.count E p) ∧ ∀ x : D.Window R, base a x.val p ∈ T)

theorem falls_good (h : D.Falls E F p) (hg : D.Good R T E p) :
    D.Good R T F p ∧ (3 ≤ D.count F p → 3 ≤ D.count E p) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨?_,by omega⟩
  rcases hg with he|⟨_,⟨m,hm⟩,hs⟩
  · have := mark_le_one T p
    exact .inl (by omega)
  by_cases hf : 3 ≤ D.count F p
  · exact .inr ⟨hf,⟨m-k,by omega⟩,hs⟩
  have hp : p ∈ T := by simpa [root] using hs (D.root R)
  exact .inl (by rw [mark_apply,ite_eq_left hp]; omega)

theorem local_repair (hq : D.Apart R T q) (hR : D.Radius R)
    (hg : ∀ᶠ p in residual Plane, D.Good R T E p) :
    ∀ᶠ p in residual Plane, D.active q E p →
      D.count (D.paint R q E) p = 1 ∧
      ∀ (x : D.Window R) i, D.changeAt R E p x i → ∀ j,
        D.Falls E (D.paint R q E) ((D.slot j).symm (D.source x.val i p)) := by
  have hw : ∀ᶠ p in residual Plane, ∀ x : D.Window R, D.Good R T E (base a x.val p) :=
    eventually_all.mpr fun _ => residual_move _ hg
  filter_upwards [hg,hw,D.almost_free R] with p hp h hf ha
  obtain ⟨_,_,hs⟩ := hp.resolve_left (by have := mark_le_one T p; have := ha.2; omega)
  have hm : p ∈ T := by simpa [root] using hs (D.root R)
  have ht := D.valid hR E p fun x => by
    rcases h x with he|⟨_,ho,_⟩
    · rw [he,mark_apply,ite_eq_left (hs x)]; exact odd_one
    exact ho
  have hi := D.input_paint hm hq ha hf ht
  have hfall (x : D.Window R) : D.Falls E (D.paint R q E) (base a x.val p) := by
    rw [Falls,← D.number_input,← D.number_input,hi]
    exact ht.lower x
  refine ⟨?_,fun x i hd j => D.ends_fall (x := x.val) (t := i) (hfall x)
    (hfall ⟨_,ht.internal x i hd⟩) j⟩
  rw [← D.number_root (R := R),hi,ht.center]

theorem simultaneous (hq : D.Apart R T q) (hR : D.Radius R)
    (hg : ∀ᶠ p in residual Plane, D.Good R T E p) :
    ∀ᶠ p in residual Plane, D.Good R T (D.paint R q E) p ∧
      (3 ≤ D.count (D.paint R q E) p → 3 ≤ D.count E p ∧ ¬q p) := by
  have hl := D.local_repair hq hR hg
  have hall := eventually_all.mpr fun j : Label a =>
    eventually_all.mpr fun x : D.Window R => eventually_all.mpr fun i : Label a =>
      residual_move ((D.slot j).trans (D.source x.val i).symm) hl
  filter_upwards [hg,hl,hall] with p hp h h'
  have hf : D.Falls E (D.paint R q E) p := by
    by_cases hs : ∃ j, D.slot j p ∈ D.flips R q E
    · obtain ⟨j,hj⟩ := hs
      obtain ⟨c,ha,x,i,hd,he⟩ := D.flip_iff.mp hj
      have hc := h' j x i
      rw [IsometryEquiv.trans_apply,← he,IsometryEquiv.symm_apply_apply] at hc
      simpa only [he,IsometryEquiv.symm_apply_apply] using (hc ha).2 x i hd j
    refine ⟨0,?_⟩
    rw [mul_zero,add_zero,count,count]
    congr 1
    apply Finset.filter_congr
    intro i _
    simp [paint,not_exists.mp hs i]
  obtain ⟨h₁,h₂⟩ := D.falls_good hf hp
  exact ⟨h₁,fun e => ⟨h₂ e,fun hq' => by have := (h ⟨hq',h₂ e⟩).1; omega⟩⟩

end RegularDissection.Blocks.Steps
