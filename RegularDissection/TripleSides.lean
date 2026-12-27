import RegularDissection.Thirds
import RegularDissection.SectorCut
import RegularDissection.Even

/-! A dissection into three times the number of sides. In the triangular
case the second trapezoid has zero horizontal width and disappears. -/
noncomputable section
open Set Pentagon Filter
open OddFour (Rule)

namespace RegularDissection
variable {n : ℕ}

theorem OrbitTiling.empty {ι : Type*} [Fintype ι] (n : ℕ) (f : ι → (Plane ≃ᵢ Plane)) :
    OrbitTiling n f (mark ∅) := by
  refine ⟨0, Rule.const (0 < (0 : ℕ)), EventuallyEq.of_eq ?_⟩
  funext x
  simp [total, dihedralSum, rotations, reflect]

theorem tile_last [NeZero n] {A v : Plane} (ha : reflectLinear A = -A) (hu : Direction n A v)
    (h₀ : 0 ≤ v 0) (h₁ : 0 < v 1) (X : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    OrbitTiling n (armMotions n 1 A) (mark (trapezoid v X L)) := by
  rcases h₀.eq_or_lt with h|h
  · have he : trapezoid v X L = ∅ := by
      ext x
      simp [trapezoid, ← h]
      grind
    rw [he]
    exact OrbitTiling.empty _ _
  exact tile_trapezoid ha hu h h₁ X hL

open Thirds

theorem odd_triple (hn : 3 ≤ n) (ho : Odd n) : CanDissect n (n*3) := by
  let _ : NeZero n := ⟨by omega⟩
  have ha := reflect_vertical n
  have hu := direction hn ho
  let i := (⟨1,by omega⟩ : Fin n)
  have he : spin i (reflectIsometry (first n)) = last n := reflection hn
  have hv : Direction n (vertical n) (last n) := he ▸ (hu.reflected ha).rotate i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := coordinates hn
  obtain ⟨hr,hh⟩ := endpoint hn
  have d := area hn
  have t₁ := tile_trapezoid ha hu h₀ h₁ 0 (le_refl 0)
  have t₂ := tile_last ha hv h₂ h₃ (3*first n 0)
    (show 0 ≤ 3*first n 1/last n 1 by positivity)
  have t₃ := tile_rhombus ha hu d i he
  have h := Grid.sector_cut hn h₀ h₁ h₂ h₃ d hr hh
  exact arm_dissection hn (((t₁.add t₂).add t₃).congr h)

theorem triple_sides (hn : 3 ≤ n) : CanDissect n (3*n) := by
  rcases Nat.even_or_odd n with h | h
  · exact even_sides hn h (by omega) (dvd_mul_of_dvd_right (dvd_mul_left n 3) 2)
  rw [mul_comm]
  exact odd_triple hn h

end RegularDissection

namespace RegularDissection

theorem remaining_from_five : SidesDivideTwice ↔
    ∀ n m : ℕ, 3 ≤ n → Odd n → 5 ≤ m → CanDissect n (n*m) := by
  rw [odd_multiples_remaining]
  refine ⟨fun h n m hn ho hm => h n m hn ho (by omega), ?_⟩
  intro h n m hn ho hm
  by_cases h₅ : 5 ≤ m
  · exact h n m hn ho h₅
  rcases (show m = 3 ∨ m = 4 by omega) with rfl|rfl
  · exact odd_triple hn ho
  rw [mul_comm]
  exact four_times_sides hn

end RegularDissection
