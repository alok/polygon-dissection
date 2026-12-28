import RegularDissection.CenterTrace28

noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable {G : Diagram} {i j : ℤ} {x y : ℂ} {L : List (ℤ × ℤ)} {check : Prop}

theorem Road.ends (p : G.Road True i x j y L) : x ∈ G.S i ∧ y ∈ G.S j := by
  induction p with
  | stay s ok => rw [G.period _ _ s]; exact ⟨ok trivial,ok trivial⟩
  | pair a b _ _ ok =>
    rw [← G.period _ _ a,← G.period _ _ b]
    exact ⟨(ok trivial).1.1,(ok trivial).2.1⟩
  | back _ h => exact h.symm
  | join _ _ h k => exact ⟨h.1,k.2⟩

theorem Road.replay (p : G.Road check i x j y L)
    (h : x ∈ G.S i ∨ y ∈ G.S j) (ok : G.read L x) : G.Road True i x j y L := by
  induction p with
  | stay s _ =>
    rw [G.period _ _ s] at h
    exact .stay s (fun _ => h.elim id id)
  | @pair i j x y a b l r q e _ =>
    have d : x+G.pairShift (a,b) = y := by unfold pairShift; dsimp; linear_combination e
    rw [read,d] at ok
    exact .pair l r q e (fun _ => ⟨ok.1,by rw [e]; exact ok.2.1⟩)
  | back p ih =>
    rw [← p.sumShift_eq,read_back] at ok
    exact (ih h.symm ok).back
  | join p _ ih ik =>
    rw [read_add,p.sumShift_eq] at ok
    rcases h with a|b
    · have left := ih (.inl a) ok.1
      exact left.join (ik (.inl left.ends.2) ok.2)
    have right := ik (.inr b) ok.2
    exact (ih (.inr right.ends.1) ok.1).join right

/-- The abstract path can be tested once at the origin. Only `read`
    depends on the point, and it uses two incidence tests per pair. -/
theorem replay_iff (h : x ∈ G.S i) :
    G.Road True i x j y L ↔ G.Road False i 0 j (y-x) L ∧ G.read L x := by
  constructor
  · intro p
    refine ⟨?_,p.read_ok⟩
    simpa only [neg_add_cancel,sub_eq_neg_add] using p.translate_free (-x)
  rintro ⟨p,ok⟩
  have w := p.translate_free x
  rw [add_zero,show x+(y-x)=y by abel] at w
  exact w.replay (.inl h) ok

end RegularDissection.Frame.Direct.Diagram
