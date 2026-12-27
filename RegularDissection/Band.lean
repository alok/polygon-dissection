import RegularDissection.Grid

/-! An isosceles triangle or trapezoid split into one straight triple
and one bent triple, without enumerating columns. -/

noncomputable section
open Set Pentagon Filter
open OddFour (Rule)

namespace RegularDissection.Grid

def band (L p q : ℝ) := 0 ≤ p ∧ 0 ≤ q ∧ L ≤ p+q ∧ p+q < L+3
def base (L p q : ℝ) := 0 ≤ p ∧ 0 ≤ q ∧ L ≤ p+q ∧ p+q < L+1
def gap (L p q : ℝ) := 0 ≤ q ∧ q < 1 ∧ L+1 ≤ p+q ∧ p+q < L+2

private theorem layers {L : ℝ} (hL : 0 ≤ L) (p q : ℝ) :
    bit (band L p q) =
      (bit (base L p q) + (bit (base L p (q-1)) + bit (base L p (q-2)))) +
      (bit (gap L p q) + (bit (gap L (p-1) q) + bit (gap L p (q-1)))) := by
  let rest := 0 ≤ p ∧ 0 ≤ q ∧ L+1 ≤ p+q ∧ p+q < L+3
  let last := 0 ≤ p ∧ 0 ≤ q ∧ L+2 ≤ p+q ∧ p+q < L+3
  let front := 0 ≤ q ∧ q < 2 ∧ L+2 ≤ p+q ∧ p+q < L+3
  have h₀ : bit (band L p q) = bit (base L p q) + bit rest := by
    apply split_bit <;> simp only [band,base,rest] <;> grind
  have h₁ : bit rest = bit (base L p (q-1)) + bit (gap L p q) + bit last := by
    have h₁' : bit rest = bit (base L p (q-1) ∨ gap L p q) + bit last := by
      apply split_bit <;> simp only [rest,base,gap,last] <;> grind
    rw [h₁', split_bit (p := base L p (q-1) ∨ gap L p q) Iff.rfl
      (by unfold base gap; grind)]
  have h₂ : bit last = bit (base L p (q-2)) + bit front := by
    apply split_bit <;> simp only [last,base,front] <;> grind
  have h₃ : bit front = bit (gap L (p-1) q) + bit (gap L p (q-1)) := by
    apply split_bit <;> simp only [front,gap] <;> grind
  rw [h₀,h₁,h₂,h₃]
  ac_rfl

variable (G : Grid) {n : ℕ} [NeZero n] {A : Plane} {L : ℝ}

theorem band_split (hL : 0 ≤ L) :
    G.selected (band L) =
      (G.selected (base L) + (shift G.v (G.selected (base L)) +
        shift ((2:ℝ) • G.v) (G.selected (base L)))) +
      (G.selected (gap L) + (shift G.u (G.selected (gap L)) + shift G.v (G.selected (gap L)))) := by
  funext x
  simp only [Pi.add_apply, step_v, step_u, twice_v, selected_apply]
  split
  · exact layers hL _ _
  simp

theorem band_tile (hL : 0 ≤ L) (ha : reflectLinear A = -A)
    (hu : Direction n A G.u) (hv : reflectLinear G.u = G.v) :
    OrbitTiling n (armMotions n 1 A) (G.selected (band L)) := by
  have hp := G.first
  have hq := G.second
  have hb : HasRule (G.selected (base L)) := by
    apply G.rule (B := L+1)
    · exact ((Coordinate.const 0).le hp).both (((Coordinate.const 0).le hq).both
        (((Coordinate.const L).le (hp.add hq)).both ((hp.add hq).lt (Coordinate.const (L+1)))))
    intro p q h
    unfold base at h
    simp only [mem_Icc]
    grind
  have hg : HasRule (G.selected (gap L)) := by
    apply G.rule (B := L+2)
    · exact ((Coordinate.const 0).le hq).both ((hq.lt (Coordinate.const 1)).both
        (((Coordinate.const (L+1)).le (hp.add hq)).both ((hp.add hq).lt (Coordinate.const (L+2)))))
    intro p q h
    unfold gap at h
    simp only [mem_Icc]
    grind
  have hh := OrbitTiling.elbow ha hu hg
  rw [hv] at hh
  rw [band_split _ hL]
  exact (OrbitTiling.line ha (hv ▸ hu.reflected ha) hb).add hh

end RegularDissection.Grid
