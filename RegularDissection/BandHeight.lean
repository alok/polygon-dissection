import RegularDissection.BandShear

/-! A vertical change by an integral number of full periods is allowed
on every real interval, including an interval of fractional width. -/
noncomputable section
open Set
namespace RegularDissection.Bands
variable {m : ℕ} [NeZero m] {D : Set XY} {a c d : ℝ}

theorem hold_ground (m : ℕ) [NeZero m] (u : List Glyph) :
    Reach m {north} 0 u.length (ground u) (ground u) :=
  Up.reach (by rfl) ⟨0,Rise.refl _ _ _⟩

theorem Up.ramps {n : ℕ} (h : Up m D (ramp a c n) (ramp a d n)) (hd : north ∈ D) :
    Reach m D 0 n (tilted a c) (tilted a d) := by
  have hr := h.reach hd
  rw [ramp_len] at hr
  exact hr.congr (ground_ramp _ _ _) (ground_ramp _ _ _)

theorem roof_ramp {n i : ℕ} (hi : i < n) {p : XY} (hp : p ∈ unit) (a c : ℝ) :
    roof (ramp a c n) i p = -⌊slope a c i p⌋ := by
  have hl : i < (ramp a c n).length := by simpa using hi
  rw [roof,entry,List.getElem?_eq_getElem hl,Option.getD_some]
  simp only [ramp,List.getElem_ofFn,incline_at _ _ _ hp]

theorem tilt_period (m : ℕ) [NeZero m] (a c : ℝ) (j : ℤ) (n : ℕ) :
    Reach m {north} 0 n (tilted a c) (tilted a (c+m*j)) := by
  refine Up.ramps (Up.periodic rfl (by simp) ?_) rfl
  intro i hi p hp
  rw [ramp_len] at hi
  rw [roof_ramp hi hp,roof_ramp hi hp]
  have he : slope a (c+m*j) i p = slope a c i p - (↑((m:ℤ)*j) : ℝ) := by
    unfold slope
    push_cast
    ring
  rw [he,Int.floor_sub_intCast,neg_sub,sub_eq_add_neg,add_comm]
  exact Int.left_modEq_add_iff.mpr (dvd_mul_right _ _)

theorem vertical_change (hd : north ∈ D) (a c l r : ℝ) (j : ℤ) :
    Reach m D l r (tilted a c) (tilted a (c+m*j)) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (r-l)
  have h := (tilt_period m a (c-a*l) j n).shift l
  rw [add_zero,slide_tilt,slide_tilt,sub_add_cancel,
    show c-a*l+m*j+a*l = c+m*j by ring] at h
  exact h.restrict hd le_rfl (by linarith)

theorem hold_tilt (hd : north ∈ D) (a c l r : ℝ) :
    Reach m D l r (tilted a c) (tilted a c) := by
  simpa using vertical_change (m := m) hd a c l r 0

theorem hold_flat (hd : north ∈ D) (l r : ℝ) :
    Reach m D l r flat flat := hold_tilt hd 0 0 l r

end RegularDissection.Bands
