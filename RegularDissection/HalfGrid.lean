import RegularDissection.Band

/-! Folding back the chosen representatives to a prescribed half-region. -/
noncomputable section
open Set Pentagon Filter

namespace RegularDissection.Grid
variable (G : Grid) {n : ℕ} [NeZero n] {A : Plane} {L : ℝ}

def half (R : ℝ → ℝ → Prop) : Set Plane := {x ∈ G.region R | G.q x ≤ G.p x}

def Swaps (i : Fin n) : Prop := ∀ x, G.p (spin i (reflectIsometry x)) = G.q x ∧
      G.q (spin i (reflectIsometry x)) = G.p x

theorem fold {ι : Type*} [Fintype ι] {g : ι → (Plane ≃ᵢ Plane)} {R : ℝ → ℝ → Prop}
    (i : Fin n) (h : G.Swaps i) (hs : ∀ p q, R p q ↔ R q p)
    (ht : OrbitTiling n g (G.selected R)) :
    OrbitTiling n g (mark (G.half R)) := by
  apply ht.fold i i
  refine (G.unfold_selected R i hs h).trans ?_
  filter_upwards [G.different] with x hx
  have hne : G.p x ≠ G.q x := fun e => hx (congrArg Int.fract e)
  rw [Pi.add_apply, reflect, turn]
  let y := spin i (reflectIsometry x)
  change bit (R (G.p x) (G.q x)) = bit (R (G.p x) (G.q x) ∧ G.q x ≤ G.p x) +
    bit (R (G.p y) (G.q y) ∧ G.q y ≤ G.p y)
  unfold y
  rw [(h x).1, (h x).2, hs (G.q x)]
  apply split_bit <;> grind

theorem half_band (i : Fin n) (hs : G.Swaps i) (hL : 0 ≤ L)
    (ha : reflectLinear A = -A) (hu : Direction n A G.u) (hv : reflectLinear G.u = G.v) :
    OrbitTiling n (armMotions n 1 A) (mark (G.half (band L))) := by
  apply G.fold i hs _ (G.band_tile hL ha hu hv)
  intro p q
  rw [band, band, add_comm p q]
  tauto

def square (p q : ℝ) := 0 ≤ p ∧ p < 3 ∧ 0 ≤ q ∧ q < 3
def strip (p q : ℝ) := 0 ≤ p ∧ p < 3 ∧ 0 ≤ q ∧ q < 1

theorem square_split : G.selected square =
    G.selected strip + (shift G.v (G.selected strip) + shift ((2:ℝ) • G.v) (G.selected strip)) := by
  funext x
  simp only [Pi.add_apply, step_v, twice_v, selected_apply]
  split
  · have he : bit (strip (G.p x) (G.q x-1)) + bit (strip (G.p x) (G.q x-2)) =
        bit (strip (G.p x) (G.q x-1) ∨ strip (G.p x) (G.q x-2)) :=
      (split_bit Iff.rfl (by unfold strip; grind)).symm
    rw [he]
    apply split_bit <;> simp only [square,strip] <;> grind
  simp

theorem half_square (i : Fin n) (hs : G.Swaps i) (ha : reflectLinear A = -A)
    (hv : Direction n A G.v) :
    OrbitTiling n (armMotions n 1 A) (mark (G.half square)) := by
  apply G.fold i hs (fun p q => by unfold square; tauto)
  rw [square_split]
  apply OrbitTiling.line ha hv
  apply G.rule (B := 3)
  · exact ((Coordinate.const 0).le G.first).both ((G.first.lt (Coordinate.const 3)).both
      (((Coordinate.const 0).le G.second).both (G.second.lt (Coordinate.const 1))))
  intro p q h
  unfold strip at h
  simp only [mem_Icc]
  grind

end RegularDissection.Grid
