import RegularDissection.DirectCost28
import Mathlib.Topology.Algebra.InfiniteSum.Real
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
variable (G : Diagram)

/-- Arbitrarily many sources, including all points of the plane.
Weights may be signed. The bound is uniform in the number of labels. -/
theorem absolute {m : ℕ} {w : Fin m × ℂ → ℝ} {M : ℝ}
    (nn : 0 ≤ M) (bound : ∀ t, |w t| ≤ M)
    (a : ℤ) (b : ℂ) (P : Script) :
    let F := fun t : Fin m × ℂ => w t * G.flux (hit m a b) P t.1.val t.2
    Summable F ∧ ∑' t, |F t| ≤ 4*P.size*M := by
  intro F
  let u := fun t => if F t < 0 then -w t else w t
  have h (D : Finset (Fin m × ℂ)) :
      ∑ t ∈ D, |F t| ≤ 4*P.size*M := by
    have e : ∀ t ∈ D, |u t| ≤ M := by
      intro t _
      unfold u
      split <;> simpa only [abs_neg] using bound t
    have B := (le_abs_self _).trans (G.charge nn e a b P)
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) B
    intro t _
    unfold u
    split
    · rename_i ht; rw [abs_of_neg ht,neg_mul]
    · rename_i ht; rw [abs_of_nonneg (le_of_not_gt ht)]
  have a₀ : Summable (fun t => |F t|) := summable_of_sum_le (fun _ => abs_nonneg _) h
  exact ⟨summable_abs_iff.mp a₀,le_of_tendsto a₀.hasSum (Filter.Eventually.of_forall h)⟩

end RegularDissection.Frame.Direct.Diagram
