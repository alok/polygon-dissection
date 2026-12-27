import RegularDissection.WideAxes

/-! The allowed directions of the three trapezoids, in coordinates of
the triangle with sides along U and V and U−V=dZ. -/
noncomputable section
open Set Pentagon
namespace RegularDissection.Bands
variable {n : ℕ} {A : Plane} {F : Chart} {d : ℝ}

structure Axes (n : ℕ) (A : Plane) (F : Chart) (d : ℝ) : Prop where
  pos : 0 < d
  east_mem : east ∈ F.allowed n A
  north_mem : north ∈ F.allowed n A
  across : (d⁻¹,-d⁻¹) ∈ F.allowed n A

theorem Axes.flip (h : Axes n A F d) : Axes n A F.flip d := by
  refine ⟨h.pos,F.flip_allowed h.north_mem,F.flip_allowed h.east_mem,?_⟩
  have he := F.flip_allowed (F.allowed_neg h.across)
  simpa using he

variable [NeZero n]

theorem Axes.front (h : Axes n A F d) (hn : 5 ≤ n) (hne : n ≠ 6) (m : ℕ) :
    Directions m (F.allowed n A) (d⁻¹,-d⁻¹) 1 :=
  ⟨h.north_mem,h.east_mem,h.across,inv_pos.mpr h.pos,by simp,.inr rfl,
    Chart.transverse hn hne h.east_mem _⟩

theorem Axes.back (h : Axes n A F d) (hn : 5 ≤ n) (hne : n ≠ 6) (m : ℕ) :
    Directions m ((F.third d).allowed n A) (1,-d) d := by
  have he : east ∈ (F.third d).allowed n A := by
    simpa [east] using F.third_allowed d (F.allowed_neg h.east_mem)
  have hu : north ∈ (F.third d).allowed n A := by
    simpa [north,h.pos.ne'] using F.third_allowed d (F.allowed_neg h.across)
  have hs : ((1,-d) : XY) ∈ (F.third d).allowed n A := by
    simpa [north] using F.third_allowed d (F.allowed_neg h.north_mem)
  exact ⟨hu,he,hs,by norm_num,by simp,.inl rfl,Chart.transverse hn hne he _⟩

theorem Axes.common (h : Axes n A F d) (hn : 5 ≤ n) (hne : n ≠ 6) (m : ℕ) [NeZero m] :
    ∃ b : ℕ, 0 < b ∧ (m ∣ b) ∧ ∀ H : ℕ, 0 < H → b ∣ H →
      Paved m (F.allowed n A) (trapezium 1 H) ∧
      Paved m (F.flip.allowed n A) (trapezium 1 H) ∧
      Paved m ((F.third d).allowed n A) (trapezium d H) := by
  obtain ⟨a,ha,hm,h₁⟩ := (h.front hn hne m).scale one_pos
  obtain ⟨b,hb,_,h₂⟩ := (h.flip.front hn hne m).scale one_pos
  obtain ⟨c,hc,_,h₃⟩ := (h.back hn hne m).scale h.pos
  refine ⟨a*(b*c),by positivity,dvd_mul_of_dvd_left hm _,?_⟩
  intro H hp hd
  exact ⟨h₁ H hp (dvd_trans (dvd_mul_right _ _) hd),
    h₂ H hp (dvd_trans (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hd),
    h₃ H hp (dvd_trans (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) hd)⟩

end RegularDissection.Bands
