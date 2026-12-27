import RegularDissection.WideBand

/-! Two slopes use a common subdivision by choosing a multiple of both
scales. The half rhombus then uses horizontal bars at that subdivision. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection
open Thirds
variable {n : ℕ} {u : Plane}

theorem Thirds.difference (hn : 3 ≤ n) (u : Plane) :
    u - reflectLinear u = (2*u 1 / length n) • vertical n := by
  have hl := length_pos hn
  change u - reflectIsometry u = _
  apply Pentagon.Plane.ext <;> simp [vertical,step]
  field_simp
  ring

theorem common_trapezoid [NeZero n] (hn : 5 ≤ n) (hne : n ≠ 6)
    (hu : Direction n (vertical n) u) (h₀ : 0 ≤ u 0) (h₁ : 0 < u 1)
    (X : ℝ) {L : ℝ} (hL : 0 ≤ L) (s : ℕ) :
    ∃ b : ℕ, 0 < b ∧ (s+2 ∣ b) ∧ ∀ H : ℕ, 0 < H → b ∣ H →
      OrbitTiling n (Tri.rays n s ((2*H:ℝ)⁻¹ • vertical n)) (mark (trapezoid u X L)) := by
  rcases h₀.eq_or_lt with h|h
  · have he : trapezoid u X L = ∅ := by
      ext x
      simp [trapezoid,← h]
      grind
    rw [he]
    exact ⟨_,by omega,dvd_refl (s+2),fun _ _ _ => OrbitTiling.empty _ _⟩
  have ha := reflect_vertical n
  have hl := length_pos (show 3 ≤ n by omega)
  rw [← Grid.horizontal_region h h₁ X L]
  exact Grid.common_half _ hn hne ha 0 (Grid.horizontal_swap h h₁ X L)
    hu (hu.reflected ha) (show 0 < 2*u 1 / length n by positivity)
    (difference (by omega) u) hL s

theorem odd_wide (hn : 5 ≤ n) (ho : Odd n) (s : ℕ) : CanDissect n (n*(s+2)) := by
  let _ : NeZero n := ⟨by omega⟩
  have hn' : 3 ≤ n := by omega
  have hne : n ≠ 6 := by rintro rfl; obtain ⟨_,h⟩ := ho; omega
  have ha := reflect_vertical n
  have hu := direction hn' ho
  let i := (⟨1,by omega⟩ : Fin n)
  have he : spin i (reflectIsometry (first n)) = last n := reflection hn'
  have hv : Direction n (vertical n) (last n) := he ▸ (hu.reflected ha).rotate i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := coordinates hn'
  obtain ⟨hr,hh⟩ := endpoint hn'
  have d := area hn'
  obtain ⟨a,ha',hm,ht⟩ := common_trapezoid hn hne hu h₀.le h₁ 0 (le_refl 0) s
  obtain ⟨b,hb,_,ht'⟩ := common_trapezoid hn hne hv h₂ h₃ (3*first n 0)
    (show 0 ≤ 3*first n 1/last n 1 by positivity) s
  let H := a*b
  have hp : 0 < H := Nat.mul_pos ha' hb
  have t₁ := ht H hp (dvd_mul_right _ _)
  have t₂ := ht' H hp (dvd_mul_left _ _)
  have hH : s+2 ∣ H := dvd_mul_of_dvd_left hm b
  have t₃ := (Grid.oblique d).half_box i (Grid.oblique_swap d i he) ha hu 0
    (show (0:ℝ) < 2*H by positivity) (show ((6*H:ℕ):ℝ) = 2*H*3 by push_cast; ring)
    (dvd_mul_of_dvd_right hH 6)
  have heq : Grid.box 0 3 = Grid.square := by funext p q; simp [Grid.box,Grid.square]
  rw [heq] at t₃
  have h := Grid.sector_cut hn' h₀ h₁ h₂ h₃ d hr hh
  exact (((t₁.add t₂).add t₃).congr h).complete hn' (by simp; ring)

end RegularDissection
