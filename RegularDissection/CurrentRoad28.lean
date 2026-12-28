import RegularDissection.CurrentSingle28

open OddFour (Rule)
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct
variable {G : Diagram} {m : ℕ} {U : ℂ → Prop} {i j : ℤ} {t t' : ℂ} {L : List (ℤ × ℤ)}

/-- The whole family of translates of an actual path contributes
    only the two endpoint sheets. Repeated visits add with signs. -/
theorem Cycle.road (C : Cycle G m) (reg : Rule U) (p : G.Road False i t j t' L)
    (ok : ∀ x, U x → G.read L (x+t)) :
    Has G m (stamp G.p U i t - stamp G.p U j t') 0 := by
  induction p with
  | stay h _ =>
    rw [stamp_change h,sub_self]
    exact .zero
  | @pair i j t v a b l r q e _ =>
    have right : ∀ x, U x → G.active b (x+v) := by
      intro x hx
      have id : x+t+G.pairShift (a,b)=x+v := by
        unfold Diagram.pairShift
        dsimp
        linear_combination e
      have h := ok x hx
      rw [Diagram.read,id] at h
      exact h.2.1
    have left : ∀ x, U x → G.active a (x+t) := by
      intro x hx
      have h := ok x hx
      rw [Diagram.read] at h
      exact h.1
    have w := (C.edge a reg t left).sub (C.edge b reg v right)
    rwa [stamp_change l,stamp_change r,stamp_change q,e,sub_self] at w
  | @back i j t v L p ih =>
    have w := ih (fun x hx => by
      have h := ok x hx
      have eq : x+v=x+t+G.sumShift L := by rw [add_assoc,p.sumShift_eq]
      rwa [eq,Diagram.read_back] at h)
    simpa only [neg_sub,neg_zero] using w.neg
  | @join i j k t v s L M p _ ih ik =>
    have h (x) (hx : U x) : G.read L (x+t) ∧ G.read M (x+v) := by
      have w := ok x hx
      rwa [Diagram.read_add,add_assoc,p.sumShift_eq] at w
    have a := ih fun x hx => (h x hx).1
    have b := ik fun x hx => (h x hx).2
    simpa only [sub_add_sub_cancel,add_zero] using a.add b

end RegularDissection.Frame.IntegerPath
