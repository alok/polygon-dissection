import RegularDissection.WideCut

/-! The three trapezoids together realize the triangular remainder
in any translate of a given pair of oblique coordinates. -/
noncomputable section
open Set Pentagon Filter
namespace RegularDissection.Bands
variable {n s : ℕ} [NeZero n] {A : Plane} {F : Chart} {d : ℝ}

theorem Chart.same {F G : Chart} (he : ∀ x, F x = G x) : F = G := by
  cases F; cases G
  congr 1
  exact funext he

theorem Chart.third_zoom (F : Chart) (c d : ℝ) :
    (F.zoom c).third d = (F.third d).zoom c := by
  apply Chart.same
  intro x
  ext <;> simp [third,zoom] <;> ring

theorem Axes.triangle_scale (h : Axes n A F d)
    (hn : 5 ≤ n) (hne : n ≠ 6) (ha : reflectLinear A = -A) (s : ℕ) :
    ∃ b : ℕ, 0 < b ∧ (s+2 ∣ b) ∧ ∀ H : ℕ, 0 < H → b ∣ H →
      ∀ c : ℝ, 0 < c → OrbitTiling n (Tri.rays n s (c⁻¹ • A))
        ((F.zoom c).piece (triangle (3*H))) := by
  obtain ⟨b,hb,hm,hh⟩ := h.common hn hne (s+2)
  refine ⟨b,hb,hm,?_⟩
  intro H hp hd c hc
  obtain ⟨h₁,h₂,h₃⟩ := hh H hp hd
  have hr : reflectLinear (c⁻¹ • A) = -(c⁻¹ • A) := by rw [map_smul,ha,smul_neg]
  have hL : Paved (s+2) (((F.zoom c).move 0 H).allowed n (c⁻¹ • A)) (trapezium 1 H) := by
    rw [Chart.move_allowed,F.zoom_allowed n A hc]
    exact h₁
  have hM : Paved (s+2) ((F.zoom c).flip.allowed n (c⁻¹ • A)) (trapezium 1 H) := by
    change Paved _ ((F.flip.zoom c).allowed _ _) _
    rw [F.flip.zoom_allowed n A hc]
    exact h₂
  have hR : Paved (s+2) ((((F.zoom c).third d).move (-(3*H)) 0).allowed n (c⁻¹ • A))
      (trapezium d H) := by
    rw [Chart.move_allowed,Chart.third_zoom,Chart.zoom_allowed _ n A hc]
    exact h₃
  have he : east ∈ (F.zoom c).allowed n (c⁻¹ • A) := by
    rw [F.zoom_allowed n A hc]
    exact h.east_mem
  exact (((hL.orbit hr).add (hM.orbit hr)).add (hR.orbit hr)).congr
    (triangle_cut he h.pos H)

theorem zoom_triangle (F : Chart) {H : ℕ} (hp : 0 < H) :
    (F.zoom (2*H)).piece (triangle (3*H)) = F.piece (triangle (3/2)) := by
  have hr : (0:ℝ) < H := by exact_mod_cast hp
  unfold Chart.piece
  congr 1
  ext x
  simp only [mem_preimage,Chart.zoom,triangle,mem_ofPred_eq,
    mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < 2*H)]
  have he (p q : ℝ) : 2*H*p + 2*H*q < 3*H ↔ p+q < 3/2 := by
    rw [← mul_add, show (3:ℝ)*H = 2*H*(3/2:ℝ) by ring,
      mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2*H)]
  rw [he]

end RegularDissection.Bands
