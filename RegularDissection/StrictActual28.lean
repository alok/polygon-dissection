import RegularDissection.StrictRead28
import RegularDissection.StrictRound28
import RegularDissection.StrictLimit28

open MeasureTheory Finset
noncomputable section
namespace RegularDissection.Frame.Central.Schedule
open Direct
variable {G : Diagram} {m : ℕ} {R : Schedule G} {f : Fin m → ℂ → ℝ} {P : ℝ}

theorem regular_row (hf : ∀ j, AlmostContinuous (f j)) (R : Schedule G) (a : ℤ) (i : ℕ) :
    AlmostContinuous (fun b => R.row f (hit m a b) i) := by
  unfold row
  apply AlmostContinuous.sum
  intro j _
  unfold testFlow
  apply AlmostContinuous.sum
  intro w _
  apply (AlmostContinuous.const _).mul
  have s := (body_convex G).addHaar_frontier volume
  have z : AlmostContinuous (send (jump G j.val) (body G)
      ((R.K i).rowScale j.val (R.state j.val (f j) i)) w) :=
    regular_send _ s (regular_scale _ _ _ s (R.regular_state (hf j) _ _)) w
  obtain ⟨g,hg,sum⟩ := read_script m a z G w.1 j.val 0
  simp only [add_zero] at sum
  convert hg using 1
  funext b
  exact (sum b).tsum_eq

/-- The correction is continuous almost everywhere on the physical
    plane, not merely as a function of the menu parameters. -/
theorem Routed.regular (h : R.Routed f P) (hf : ∀ j, AlmostContinuous (f j)) (a : ℤ) :
    AlmostContinuous (R.correction f a) := by
  refine AlmostContinuous.uniform (g:=fun n b =>
    ∑ i ∈ range (n+1), R.row f (hit m a b) i) ?_ ?_
  · intro n
    exact AlmostContinuous.sum _ (fun i _ => regular_row hf R a i)
  intro δ hδ
  obtain ⟨n,r⟩ := h.uniform hδ
  exact ⟨n,r a⟩

end RegularDissection.Frame.Central.Schedule
