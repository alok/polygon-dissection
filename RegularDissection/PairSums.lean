import RegularDissection.Joint
import RegularDissection.Shifted

/-! A sum of paired endpoint functions can be moved and joined inside the frame. -/
noncomputable section
open Set Pentagon Filter
open scoped Classical
namespace RegularDissection.Blocks.Steps

variable {n a b N L k : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {c s d : ℝ}
  {ι : Type} [Fintype ι] {T : Set Plane} {u v : Signal}

/-- All translation pairs here are required to stay in T, including the target. -/
inductive Paired (n N L k : ℕ) (T : Set Plane) : Signal → Prop
  | zero : Paired n N L k T 0
  | add {u v : Signal} : Paired n N L k T u → Paired n N L k T v → Paired n N L k T (u+v)
  | congr {u v : Signal} : Paired n N L k T u → u =ᶠ[residual Plane] v → Paired n N L k T v
  | step (i j : Option (Fin n)) (E : Set Plane) (hr : PlaneRule (· ∈ E))
      (he : E ⊆ T) (hk : E ⊆ jump N L k i j ⁻¹' T) :
      Paired n N L k T (ink E + ink (jump N L k i j '' E))

theorem Paired.sum {u : ι → Signal} (h : ∀ i, Paired n N L k T (u i)) :
    Paired n N L k T (∑ i, u i) := by
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i t hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

structure Cut (n N L : ℕ) (T : Set Plane) (s d : ℝ) (ι : Type) [Fintype ι] where
  cell : ι → Set Plane
  index : ι → Option (Fin n)
  rule : ∀ i, PlaneRule (· ∈ cell i)
  cover : (∑ i, ink (cell i)) =ᶠ[residual Plane] ink T
  inside : ∀ i, ∀ x ∈ cell i, deep n s d (inward N L (index i) x)

namespace Cut
section
variable (U : Cut n N L T s d ι)

def act := transfer U.cell (fun i => inward N L (U.index i))

theorem act_congr (h : u =ᶠ[residual Plane] v) : U.act u =ᶠ[residual Plane] U.act v := by
  apply sum_eventually
  intro i
  exact push_congr _ (EventuallyEq.mul (EventuallyEq.refl _ _) h)

end

variable (U : Cut (a*b) N L T s (d+3*c+‖D.v‖) ι)

theorem paired (hm : D.Margins N c) (hu : Paired (a*b) N L k T u) :
    D.Boundary s d (copies a b (U.act u)) := by
  induction hu with
  | zero => rw [map_zero,copies_zero]; exact .zero
  | add _ _ h₁ h₂ => rw [map_add,sum_copies]; exact h₁.add h₂
  | congr _ he ih => exact ih.congr (copies_congr (U.act_congr he))
  | step i j E hr he hk =>
    apply joint U.cover _ _ he hk
    intro l m
    exact hm.shifted_translation k i j (U.index l) (U.index m)
      (((U.rule l).both hr).both ((U.rule m).comp _))
      (fun x hx => U.inside l x hx.1.1) (fun _ hx => U.inside m _ hx.2)

theorem edge (hm : D.Margins N c) {E : Set Plane} (hr : PlaneRule (· ∈ E))
    (he : E ⊆ T) (hk : E ⊆ D.G ⁻¹' T) :
    D.Boundary s d (copies a b (U.act (ink E + ink (D.G '' E)))) := by
  apply joint U.cover _ _ he hk
  intro l m
  exact hm.shifted_edge (U.index l) (U.index m)
    (((U.rule l).both hr).both ((U.rule m).comp _))
    (fun x hx => U.inside l x hx.1.1) (fun _ hx => U.inside m _ hx.2)

end Cut
end RegularDissection.Blocks.Steps
