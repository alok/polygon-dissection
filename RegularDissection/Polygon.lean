import RegularDissection.Rules
import OddFour.Criterion

open Set
open OddFour (Plane polygon vertex Rule polygon_closure_interior polygon_interior_nonempty)
open scoped Classical

namespace RegularDissection

/-- This form keeps the original finite indexing, for instance a product of two finite sets. -/
theorem polygon_of_rule {n : ℕ} (hn : 3 ≤ n) {E : Set ℂ} {B : Set Plane}
    {ι : Type*} [Fintype ι] {f : ι → (Plane ≃ᵢ Plane)}
    (hr : Rule (· ∈ E)) (hb : Dense B)
    (hc : ∀ x ∈ B, hits f E x = (polygon n).indicator (fun _ => 1) x) :
    Dissects (polygon n) (prototype E) f :=
  dissection_of_rule ((Set.finite_range (vertex n)).isCompact_convexHull ℝ)
    (polygon_closure_interior hn) (polygon_interior_nonempty hn) hr hb hc

end RegularDissection
