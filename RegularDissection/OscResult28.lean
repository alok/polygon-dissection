import RegularDissection.OscBalance28

open MeasureTheory
noncomputable section
namespace RegularDissection.Frame.Central
open Direct
variable {G : Diagram} {m : ℕ}

namespace Schedule
variable (R : Schedule G) (f : Fin m → ℂ → ℝ)

/-- Summability on edges is uniform after summing over all references.
    The state bound is per reference. -/
structure Routed (P : ℝ) : Prop where
  available : ∀ j, Kernel.available G (R.region 0) j.val (f j)
  valid : ∀ j x, f j x ≠ 0 → x ∈ G.S j.val
  bound : ∃ M C : ℝ, ∀ j : Fin m, ∀ i x, |R.state j.val (f j) i x| ≤ ceiling G M C i
  price : ∀ a b, Summable (R.cost f a b) ∧ ∑' i, R.cost f a b i ≤ P

end Schedule

/-- The same finite menus work for every number of reference labels,
    every choice of initial data, and every physical edge. -/
theorem route (fine : G.err ≤ G.s/104) {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s)
    (strip : ∀ j y, innerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ outerR c-G.s → y ∈ G.S j)
    (far : ∀ j y, outerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ 1-G.s → y ∈ G.B j)
    (n : ℕ) (hn : 0 < n) :
    ∃ R : Schedule G, R.start=n ∧ ∀ m : ℕ, ∀ f : Fin m → ℂ → ℝ, ∀ M U : ℝ,
    (∀ j x, f j x ≠ 0 → x ∈ G.S j.val) →
    (∀ j, near_source c G.s (f j)) →
    0 ≤ M → 0 ≤ U → (∀ j x, |f j x| ≤ M) →
    (∀ j, Integrable (f j)) → (∀ j, (∫ x, f j x) = 0) →
    (∀ j, fifth (1.5*G.err*G.step^n) U (f j)) →
    R.Routed f ((2:ℝ)^n / volume.real (body G) * (4.3*M*c*area 1 + 113*U)) := by
  obtain ⟨R,hnr,first,rad⟩ := plan G fine hc cap narrow len strip far n hn
  obtain ⟨hd,small,hs⟩ := accuracy G fine hn
  refine ⟨R,hnr,?_⟩
  intro m f M U src support hm hu bound hf zero osc
  obtain ⟨⟨C,h⟩,price⟩ := R.physical hc cap narrow len first hd small (G.single_step fine).1 hs
    (fun i => by rw [rad,pow_add,← mul_assoc]) support hm hu bound hf zero osc
  rw [hnr] at price
  refine ⟨?_,src,⟨M,C,h⟩,price⟩
  intro j
  rw [first]
  exact first_cover G (support j)

end RegularDissection.Frame.Central
