import RegularDissection.OscFix28
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Central
open Direct Schedule

/-- Finite geometry and first-round data suffice. The conclusion holds
    pointwise on the whole diagram, with the specified residual margin. -/
theorem unit_flow {G : Diagram} {m n : ℕ} {c M U ε : ℝ}
    (hm : 0 < m) (hp : G.p ∣ m) (hq : G.q ∣ m) (ht : (m:ℝ)*G.t=2*Real.pi)
    (per : ∀ i j : ℤ, (m:ℤ) ∣ j-i → G.B j=G.B i)
    (fine : G.err ≤ G.s/104) (hc : 0 < c) (cap : c ≤ 1/6)
    (narrow : G.s ≤ c/500) (len : |‖G.z‖-0.575| ≤ G.s)
    (strip : ∀ j y, innerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ outerR c-G.s → y ∈ G.S j)
    (far : ∀ j y, outerR c+G.s ≤ ‖y‖ → ‖y‖ ≤ 1-G.s → y ∈ G.B j)
    (hn : 0 < n) (u f : Fin m → ℂ → ℝ)
    (src : ∀ j x, f j x ≠ 0 → x ∈ G.S j.val)
    (support : ∀ j, near_source c G.s (f j))
    (hm' : 0 ≤ M) (hu : 0 ≤ U) (bound : ∀ j x, |f j x| ≤ M)
    (hf : ∀ j, Integrable (f j)) (zero : ∀ j, (∫ x, f j x) = 0)
    (oscill : ∀ j, fifth (1.5*G.err*G.step^n) U (f j))
    (room : ∀ a : Fin m, ∀ x, if G.edge a.val x (x+ray G.z G.t a.val) then
      (2:ℝ)^n / volume.real (body G) * (4.3*M*c*area 1 + 113*U)+ε ≤ u a x else u a x = 0)
    (err : ∀ i x, (∑ a ∈ labels m G.p i, (u a x+f a x)) = if x ∈ G.S i then 1 else 0)
    (exactT : ∀ i y, (∑ a ∈ labels m G.q i, u a (y-ray G.z G.t a.val)) =
      if y ∈ G.B i then 1 else 0) :
    ∃ v, UnitFlow G m ε v := by
  obtain ⟨R,_,h⟩ := route fine hc cap narrow len strip far n hn
  exact ⟨_,(h m f M U src support hm' hu bound hf zero oscill).fix hm hp hq ht per
    u room err exactT⟩

end RegularDissection.Frame.Central
