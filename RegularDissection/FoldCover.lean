import RegularDissection.PairSums
import RegularDissection.Combine

/-! Apply the same inward transport to the two decompositions of the defect. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Blocks.Steps
variable {a b N L k : ℕ} [NeZero a] [NeZero b] {D : Steps a b} {s c d : ℝ}
  {ι : Type} [Fintype ι] {E U : Set Plane} {u : Signal}

theorem Collar.defect (h : D.Collar s U E)
    (hu : copies a b u =ᶠ[residual Plane] ink (enlarged (a*b) s)) :
    ∀ᶠ x in residual Plane, x ∉ U →
      copies a b (u + (ink E + ink (D.G '' E))) x = 0 := by
  rw [sum_copies,← push_ink,← D.parity_ends]
  filter_upwards [h.exact_outside,hu] with x hx he hn
  rw [Pi.add_apply,he,parity,hx hn,ink_nat,CharTwo.add_self_eq_zero]

theorem Collar.initial (h : D.Collar s U E) (hd : 0 ≤ d)
    (hm : D.Margins N c) (hi : ∀ x ∈ U, deep (a*b) s d x)
    (A : Cut (a*b) N L (enlarged (a*b) s) s (d+3*c+‖D.v‖) ι)
    (fix : ∀ w, (∀ᶠ x in residual Plane, x ∉ U → copies a b w x = 0) →
        copies a b (A.act w) =ᶠ[residual Plane] copies a b w)
    (hp : Paired (a*b) N L k (enlarged (a*b) s) u)
    (hu : copies a b u =ᶠ[residual Plane] ink (enlarged (a*b) s)) :
    ∃ P, D.Initial s d P := by
  apply h.combine hd hi
  have hb := (A.paired hm hp).add (A.edge hm h.rule h.source h.target)
  rw [← sum_copies,← map_add] at hb
  apply hb.congr
  apply (fix _ (h.defect hu)).trans
  rw [sum_copies,← push_ink,← D.parity_ends]
  exact hu.add (EventuallyEq.refl _ _)

end RegularDissection.Blocks.Steps
