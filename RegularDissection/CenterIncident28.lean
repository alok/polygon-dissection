import RegularDissection.CenterMenu28
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
open Central.Schedule
variable (G : Diagram)

/-- False is a source, true is a target. For either type of vertex,
    record one incident label and use the source of that edge. -/
def areaAt (side : Bool) (i : ℤ) := if side then G.B i else G.S i
def modulus (side : Bool) := if side then G.q else G.p
def foot (side : Bool) (a : ℤ) : ℂ := if side then -ray G.z G.t a else 0
def incident (side : Bool) (i : ℤ) (x : ℂ) (a : ℤ) : Prop :=
  (G.modulus side:ℤ) ∣ a-i ∧
    G.edge a (x+G.foot side a) (x+G.foot side a+ray G.z G.t a)

/-- The only use of the unit flow in the connectivity proof. It may be
    signed and need not have any regularity. -/
theorem touched {m : ℕ} {ε : ℝ} {u : Fin m → ℂ → ℝ} (flow : UnitFlow G m ε u)
    (side : Bool) (i : ℤ) {x : ℂ} (hx : x ∈ G.areaAt side i) :
    ∃ a : Fin m, G.incident side i x a.val := by
  have one : (∑ a ∈ Central.Schedule.labels m (G.modulus side) i, u a (x+G.foot side a.val))=1 := by
    cases side
    · change x ∈ G.S i at hx
      simpa only [modulus,foot,Bool.false_eq_true,ite_false,add_zero,ite_eq_left hx] using flow.2.1 i x
    · change x ∈ G.B i at hx
      simpa only [modulus,foot,ite_true,sub_eq_add_neg,ite_eq_left hx] using flow.2.2 i x
  by_contra no
  have zero : (∑ a ∈ Central.Schedule.labels m (G.modulus side) i, u a (x+G.foot side a.val))=0 := by
    apply sum_eq_zero
    intro a ha
    have h := flow.1 a (x+G.foot side a.val)
    split at h
    · rename_i ok
      exact (no ⟨a,(mem_filter.mp ha).2,ok⟩).elim
    exact h
  exact one_ne_zero (one.symm.trans zero)

theorem change_foot (side : Bool) {i a b : ℤ}
    (ha : (G.modulus side:ℤ) ∣ a-i) (hb : (G.modulus side:ℤ) ∣ b-i) :
    G.link a b (G.foot side b-G.foot side a) := by
  have h : (G.modulus side:ℤ) ∣ b-a := by
    rw [show b-a=(b-i)-(a-i) by abel]
    exact dvd_sub hb ha
  cases side
  · simpa [foot] using G.same_source (i:=a) (j:=b) h
  · change G.link a b (-ray G.z G.t b- -ray G.z G.t a)
    rw [neg_sub_neg]
    exact G.shared_target h

end RegularDissection.Frame.Direct.Diagram
