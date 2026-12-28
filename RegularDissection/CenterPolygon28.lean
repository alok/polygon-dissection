import RegularDissection.CenterSelect28
import Mathlib.Data.Fintype.Pi

open OddFour (Flat Rule)
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Direct.Diagram
open Central.Schedule
variable (G : Diagram) {m : ℕ}

/-- A finite affine decision selects one actual path on every reachable
    pair. Ties including those on the boundary are resolved by the rule.
    Uniform in the two layer numbers for a fixed displacement. -/
theorem polygon_paths (hm : 0 < m) (hp : G.p ∣ m) (hq : G.q ∣ m)
    (cycle : (m:ℝ)*G.t=2*Real.pi) (fine : G.costep ≤ G.s/2)
    (domain : ∀ i x, x ∈ G.S i → ‖x‖ ≤ 2*‖G.z‖)
    (poly : G.Polygonal) {ε : ℝ} {f : Fin m → ℂ → ℝ} (flow : UnitFlow G m ε f)
    (l r : Bool) (u : ℂ) :
    ∃ L : (Fin 6 → Fin m) → List (ℤ × ℤ),
      ∀ i j : ℤ, ∃ Q : (Fin 6 → Fin m) → ℂ → Prop,
      (∀ a, Rule (Q a)) ∧
      (∀ a b x, Q a x → Q b x → a=b) ∧
      (∀ a x, Q a x → G.viable l r i j u (a 0).val (a 1).val (L a) x) ∧
      ∀ x, (∃ a, Q a x) ↔ x ∈ G.areaAt l i ∧ x+u ∈ G.areaAt r j ∧
        G.abstractMove l r i j u := by
  obtain ⟨M,hM⟩ := G.components hm hp hq cycle fine domain
    (fun side i _ => G.touched flow side i) l r u
  let L (a : Fin 6 → Fin m) := M (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
  refine ⟨L,?_⟩
  intro i j
  let P (a : Fin 6 → Fin m) (x : ℂ) :=
    x ∈ G.areaAt l i ∧ x+u ∈ G.areaAt r j ∧
    G.viable l r i j u (a 0).val (a 1).val (L a) x
  have good (a) : Rule (P a) :=
    (poly.area l i).both (((poly.area r j).comp (Flat.id.add (Flat.const u))).both
      (poly.viable _ _ _ _ _ _ _ _))
  obtain ⟨Q,reg,sub,uniq,all⟩ := Center.select_one P good
  refine ⟨Q,reg,uniq,fun a x q => (sub a x q).2.2,?_⟩
  intro x
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,c,v⟩ := sub _ _ ha
    exact ⟨b,c,(hM i j x b c).mpr ⟨a 0,a 1,a 2,a 3,a 4,a 5,v⟩⟩
  rintro ⟨b,c,p⟩
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,v⟩ := (hM i j x b c).mp p
  exact all x ⟨![a₁,a₂,a₃,a₄,a₅,a₆],b,c,v⟩

end RegularDissection.Frame.Direct.Diagram
