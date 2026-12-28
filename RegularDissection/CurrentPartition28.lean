import RegularDissection.CurrentPair28

open OddFour (Rule)
open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.IntegerPath
open Direct Central.Schedule
variable {G : Diagram} {m : ℕ} {U : ℂ → Prop} {i j : ℤ} {u : ℂ}

/-- No path data or extra multiplicity hypotheses beyond the pointwise
    partition. -/
theorem stamp_union {I : Type*} [Fintype I] {P : I → ℂ → Prop}
    (sub : ∀ a x, P a x → U x)
    (uniq : ∀ a b x, P a x → P b x → a=b)
    (all : ∀ x, U x → ∃ a, P a x) (p : ℕ) (i : ℤ) (t : ℂ) :
    (∑ a, stamp p (P a) i t) = stamp p U i t := by
  funext j x
  rw [Finset.sum_apply,Finset.sum_apply]
  simp only [stamp]
  by_cases ok : (p:ℤ) ∣ i-j
  case neg => simp [ok]
  simp only [ok,ite_true]
  by_cases h : U (x-t)
  · obtain ⟨a,ha⟩ := all _ h
    rw [sum_eq_single a]
    · simp [mark,ha,h]
    · intro b _ ne
      have hb : ¬P b (x-t) := fun hb => ne (uniq _ _ _ hb ha)
      simp [mark,hb]
    simp
  have empty (a) : ¬P a (x-t) := fun q => h (sub _ _ q)
  simp [mark,empty,h]

structure Input (G : Diagram) (m : ℕ) extends Cycle G m where
  fine : G.costep ≤ G.s/2
  domain : ∀ i x, x ∈ G.S i → ‖x‖ ≤ 2*‖G.z‖
  poly : G.Polygonal
  flow : ∃ ε f, UnitFlow G m ε f

theorem Input.patch (A : Input G m) (reg : Rule U)
    (ends : ∀ x, U x → x ∈ G.S i ∧ x+u ∈ G.B j)
    (reach : G.abstractMove false true i j u) :
    Has G m (stamp G.p U i 0) (stamp G.q U j u) := by
  obtain ⟨_,_,flow⟩ := A.flow
  obtain ⟨L,h⟩ := G.polygon_paths A.pos A.hp A.hq A.turn A.fine A.domain A.poly flow false true u
  obtain ⟨Q,rule,uniq,v,all⟩ := h i j
  let P (a : Fin 6 → Fin m) (x : ℂ) := U x ∧ Q a x
  have sub : ∀ a x, P a x → U x := fun _ _ h => h.1
  have one : ∀ a b x, P a x → P b x → a=b := fun a b x l r => uniq _ _ _ l.2 r.2
  have cover : ∀ x, U x → ∃ a, P a x := by
    intro x hx
    obtain ⟨l,r⟩ := ends x hx
    obtain ⟨a,ha⟩ := (all x).mpr ⟨l,r,reach⟩
    exact ⟨a,hx,ha⟩
  have term (a) : Has G m (stamp G.p (P a) i 0) (stamp G.q (P a) j u) :=
    A.toCycle.pair (reg.both (rule a)) (fun x h => v a x h.2)
  rw [← stamp_union sub one cover G.p i 0,← stamp_union sub one cover G.q j u]
  exact Has.sum (R:=fun a => stamp G.p (P a) i 0) (D:=fun a => stamp G.q (P a) j u) term

end RegularDissection.Frame.IntegerPath
