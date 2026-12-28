import RegularDissection.CurrentRoad28

open OddFour (Rule)
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct
variable {G : Diagram} {m : ℕ} {U : ℂ → Prop} {i j a b : ℤ} {u : ℂ} {L : List (ℤ × ℤ)}

theorem stamp_empty (h : ¬∃ x, U x) (p : ℕ) (i : ℤ) (t : ℂ) : stamp p U i t = 0 := by
  push Not at h
  funext j x
  simp [stamp,mark,h]

theorem Cycle.pair (C : Cycle G m) (reg : Rule U)
    (valid : ∀ x, U x → G.viable false true i j u a b L x) :
    Has G m (stamp G.p U i 0) (stamp G.q U j u) := by
  by_cases ex : ∃ x, U x
  case neg =>
    rw [stamp_empty ex,stamp_empty ex]
    exact .zero
  obtain ⟨x,hx⟩ := ex
  obtain ⟨l,r,p⟩ := valid x hx
  have li : (G.p:ℤ) ∣ a-i := l.1
  have rj : (G.q:ℤ) ∣ b-j := r.1
  let v := u-ray G.z G.t b
  have eq : G.Road False a 0 b v L := by
    have q := p.translate_free (-x)
    change G.Road False a (-x+(x+0)) b (-x+(x+u+ -ray G.z G.t b)) L at q
    rwa [show -x+(x+0)=0 by abel,show -x+(x+u+ -ray G.z G.t b)=v by unfold v;abel] at q
  have hit : ∀ z, U z → G.active b (z+v) := by
    intro z hz
    rw [show z+v=z+u+ -ray G.z G.t b by unfold v; abel]
    exact (valid z hz).2.1.2
  have h := C.road reg eq (fun z hz => (valid z hz).2.2.read_ok)
  have k := C.edge b reg v hit
  have w := h.add k
  rwa [sub_add_cancel,zero_add,stamp_change li,stamp_change rj,
    show v+ray G.z G.t b=u from sub_add_cancel _ _] at w

theorem Has.sum {I : Type*} [Fintype I] {R D : I → Sheet}
    (h : ∀ i, Has G m (R i) (D i)) : Has G m (∑ i, R i) (∑ i, D i) := by
  suffices k : ∀ J : Finset I, Has G m (∑ i ∈ J, R i) (∑ i ∈ J, D i) from k _
  intro J
  induction J using Finset.induction_on with
  | empty => simpa using (Has.zero (G:=G) (m:=m))
  | @insert a J ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a).add ih

end RegularDissection.Frame.IntegerPath
