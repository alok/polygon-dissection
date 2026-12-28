import RegularDissection.ThinGrid28
import RegularDissection.ThinEntry28
import RegularDissection.ThinCost28

open Finset
open scoped Classical
noncomputable section
namespace RegularDissection.Frame.Phase28

/-- A single charge on the common motion. Even the coarser grid bound
obtained without adjacent-row parity gives positive slack. -/
theorem strip_price {D : ℝ} {α : Type*} {S A : Finset α} {E : Data 1}
    {event : α → Visit 1} {path : α → Road} {arc : ℂ → ℕ → ℝ}
    {x : ℂ} {i : ℕ} {N : ℕ} {T : Data N} {U : Finset (Visit N)}
    (arg : ℂ → ℝ) (L : Layout T U 7 2)
    (ha : deviations T U (physicalAngle arg T x i) 0.36 0.78 0.227 0.229 0.016)
    (g : Visible T x i U arc (0.149*D) (0.315*D))
    (e : Entry E x i S event path arc (1.011*D) (0.315*D)) (hd : 0 < D)
    (sub : A ⊆ S) (walk : Tracks E A event path arc D)
    {X Y : ℝ} {P : Finset (ℝ × ℝ)} {o : ℝ × ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hX : X ≤ 0.413) (hY : Y ≤ 0.096)
    (grid : ∀ p ∈ P, coset28 X Y o p)
    (box : ∀ p ∈ P, |p.1| ≤ 1.001 ∧ |p.2| ≤ 0.160)
    {B Z W : ℝ} (hb : 0 ≤ B) (bd : B ≤ 43.78) (hA : 750000 ≤ (T.a:ℝ))
    (hw : (0.00420 ≤ Z ∧ 0.95 ≤ W) ∨ (0.00499 ≤ Z ∧ 0.59 ≤ W)) :
    let C := 2*X*Y*P.card
    let cost := bill (visits U A event) (visits U S event) C B T.a Z W
    cost < 0.988 ∧ (C ≤ 0.935 → cost < 0.926) := by
  obtain ⟨m,n⟩ := two_supports arg L ha g e hd sub walk
  have h := thin_grid hx hy hX hY grid box
  have k := discount (C:=2*X*Y*P.card) hA m n (by positivity) hb bd hw
  exact ⟨k.1 h,k.2⟩

end RegularDissection.Frame.Phase28
