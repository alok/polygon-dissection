import RegularDissection.HalfGrid

/-! The half of a reflected trapezoid in Cartesian coordinates. -/
noncomputable section
open Set Pentagon Filter

namespace RegularDissection

variable {A u : Plane} {n : ℕ} {L : ℝ}

/-- Above the real axis, start at abscissa X with initial height L times
the vertical step. The upper edge consists of three copies of u. -/
def trapezoid (u : Plane) (X L : ℝ) : Set Plane :=
  {x | X ≤ x 0 ∧ x 0 < X + 3 * u 0 ∧ 0 ≤ x 1 ∧
    u 0 * (x 1 - L * u 1) ≤ u 1 * (x 0-X)}

namespace Grid

def horizontal (ha : 0 < u 0) (hb : 0 < u 1) (X L : ℝ) : Grid where
  u := u
  v := reflectLinear u
  p := fun x => ((x 0-X) / u 0 + L + x 1 / u 1) / 2
  q := fun x => ((x 0-X) / u 0 + L - x 1 / u 1) / 2
  first := ((((Coordinate.x.sub (.const X)).div _).add (.const L)).add (.div .y _)).div _
  second := ((((Coordinate.x.sub (.const X)).div _).add (.const L)).sub (.div .y _)).div _
  along := by
    intro x
    simp only [plane_sub_apply]
    constructor <;> field_simp <;> ring
  across := by
    intro x
    have h₀ : reflectLinear u 0 = u 0 := reflectIsometry_apply_zero u
    have h₁ : reflectLinear u 1 = -u 1 := reflectIsometry_apply_one u
    simp only [plane_sub_apply,h₀,h₁]
    constructor <;> field_simp <;> ring

theorem horizontal_swap [NeZero n] (ha : 0 < u 0) (hb : 0 < u 1) (X L : ℝ) :
    (horizontal ha hb X L).Swaps (0 : Fin n) := by
  intro x
  simp [horizontal, sub_eq_add_neg, neg_div]

theorem horizontal_region (ha : 0 < u 0) (hb : 0 < u 1) (X L : ℝ) :
    (horizontal ha hb X L).half (band L) = trapezoid u X L := by
  let G := horizontal ha hb X L
  ext x
  have hx : u 0 * (G.p x + G.q x - L) = x 0 - X := by
    dsimp only [G,horizontal]
    field_simp
    ring
  have hy : u 1 * (G.p x - G.q x) = x 1 := by
    dsimp only [G,horizontal]
    field_simp
    ring
  have h₁ : X ≤ x 0 ↔ L ≤ G.p x + G.q x := by
    rw [← sub_nonneg, ← hx, mul_nonneg_iff_of_pos_left ha, sub_nonneg]
  have h₂ : x 0 < X + 3 * u 0 ↔ G.p x + G.q x < L+3 := by
    have hmul : u 0 * (G.p x + G.q x) < u 0 * (L+3) ↔ G.p x + G.q x < L+3 :=
      mul_lt_mul_iff_right₀ ha
    rw [← hmul]
    constructor <;> intro h <;> linarith
  have h₃ : 0 ≤ x 1 ↔ G.q x ≤ G.p x := by
    rw [← hy, mul_nonneg_iff_of_pos_left hb, sub_nonneg]
  have h₄ : u 0 * (x 1 - L * u 1) ≤ u 1 * (x 0-X) ↔ 0 ≤ G.q x := by
    rw [← hx, ← hy, ← sub_nonneg]
    have hm : 0 < 2 * u 0 * u 1 := by positivity
    rw [show u 1 * (u 0 * (G.p x + G.q x - L)) -
      u 0 * (u 1 * (G.p x - G.q x) - L * u 1) = 2 * u 0 * u 1 * G.q x by ring,
      mul_nonneg_iff_of_pos_left hm]
  change ((0 ≤ G.p x ∧ 0 ≤ G.q x ∧ L ≤ G.p x+G.q x ∧ G.p x+G.q x < L+3) ∧
    G.q x ≤ G.p x) ↔ _
  simp only [trapezoid, mem_ofPred_eq, h₁,h₂,h₃,h₄]
  grind

end Grid

theorem tile_trapezoid [NeZero n] (ha : reflectLinear A = -A) (hu : Direction n A u)
    (h₀ : 0 < u 0) (h₁ : 0 < u 1) (X : ℝ) (hL : 0 ≤ L) :
    OrbitTiling n (armMotions n 1 A) (mark (trapezoid u X L)) := by
  rw [← Grid.horizontal_region h₀ h₁]
  exact Grid.half_band _ 0 (Grid.horizontal_swap h₀ h₁ X L) hL ha hu rfl

end RegularDissection
