import RegularDissection.OscLayer28
import RegularDissection.OscOutside28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P ε : ℝ}

/-- Equalities at every physical vertex, including boundary points.
    Outside the diagram the incident weight must be zero. -/
def UnitFlow (G : Diagram) (m : ℕ) (ε : ℝ) (u : Fin m → ℂ → ℝ) : Prop :=
  (∀ a : Fin m, ∀ x, if G.edge a.val x (x+ray G.z G.t a.val) then ε ≤ u a x else u a x = 0) ∧
  (∀ i x, (∑ a ∈ labels m G.p i, u a x) = if x ∈ G.S i then 1 else 0) ∧
  (∀ i y, (∑ a ∈ labels m G.q i, u a (y-ray G.z G.t a.val)) =
    if y ∈ G.B i then 1 else 0)

/-- The first approximation need only be exact at the targets. The
    source error may be split in any way between reference directions. -/
theorem Routed.fix (h : R.Routed f P) (hm : 0 < m) (hp : G.p ∣ m)
    (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi)
    (per : ∀ i j : ℤ, (m:ℤ) ∣ j-i → G.B j=G.B i)
    (u : Fin m → ℂ → ℝ)
    (room : ∀ a : Fin m, ∀ x, if G.edge a.val x (x+ray G.z G.t a.val) then
      P+ε ≤ u a x else u a x = 0)
    (err : ∀ i x, (∑ a ∈ labels m G.p i, (u a x+f a x)) = if x ∈ G.S i then 1 else 0)
    (exactT : ∀ i y, (∑ a ∈ labels m G.q i, u a (y-ray G.z G.t a.val)) =
      if y ∈ G.B i then 1 else 0) :
    UnitFlow G m ε (fun a x => u a x + R.correction f a.val x) := by
  refine ⟨?_,?_,?_⟩
  · intro a x
    dsimp only
    have r := room a x
    split
    · rename_i t
      rw [ite_eq_left t] at r
      linarith only [r,(abs_le.mp (h.absolute a.val x).2).1]
    · rename_i t
      rw [ite_eq_right t] at r
      rw [r,h.off hp ht per a.val x t,add_zero]
  · intro i x
    rw [sum_add_distrib,(h.layers hm hp hq ht i x).1,← sum_add_distrib]
    exact err i x
  · intro i y
    rw [sum_add_distrib,(h.layers hm hp hq ht i y).2,add_zero,exactT]

end RegularDissection.Frame.Central.Schedule
